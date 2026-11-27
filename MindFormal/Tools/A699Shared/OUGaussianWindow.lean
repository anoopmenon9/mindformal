import MindFormal.Tools.A699Shared.OUMeanPotential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- The rescaled inner Gaussian mass at distance `u / q²` from the
absorbing endpoint, with inverse noise size `q`. -/
def ouGaussianWindow (ν T d q u : ℝ) : ℝ :=
  ∫ v in -(q * T)..q * d - u / q, Real.exp (-ν * v ^ 2)

def ouGaussianLimit (ν T : ℝ) : ℝ :=
  if T = 0 then Real.sqrt (Real.pi / ν) / 2 else Real.sqrt (Real.pi / ν)

theorem ouGaussianWindow_continuous (ν T d q : ℝ) :
    Continuous (ouGaussianWindow ν T d q) := by
  have hg : Continuous (fun v : ℝ ↦ Real.exp (-ν * v ^ 2)) := by fun_prop
  have hp : Continuous (fun z : ℝ ↦ ∫ v in -(q * T)..z, Real.exp (-ν * v ^ 2)) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hg.integral_hasStrictDerivAt (-(q * T)) z).hasDerivAt.continuousAt
  exact hp.comp (continuous_const.sub (continuous_id.div_const q))

theorem ouGaussianWindow_bounds {ν T d q u : ℝ} (hν : 0 < ν)
    (hends : -(q * T) ≤ q * d - u / q) :
    0 ≤ ouGaussianWindow ν T d q u ∧
      ouGaussianWindow ν T d q u ≤ Real.sqrt (Real.pi / ν) := by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hends fun _ ↦ (Real.exp_pos _).le
  · rw [ouGaussianWindow, intervalIntegral.integral_of_le hends, ← integral_gaussian ν]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hν)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- The inner mass tends to a full Gaussian for a positive target and a
half Gaussian at the physical reflecting floor. Both moving endpoints
are evaluated; the half factor is not supplied as a prefactor premise. -/
theorem ouGaussianWindow_tendsto {ν T d : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hd : 0 < d) (u : ℝ) :
    Tendsto (fun q ↦ ouGaussianWindow ν T d q u) atTop (𝓝 (ouGaussianLimit ν T)) := by
  have hupper : Tendsto (fun q : ℝ ↦ q * d - u / q) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      ((tendsto_mul_const_atTop_of_pos hd).2 tendsto_id).atTop_add
        (tendsto_id.const_div_atTop u).neg
  by_cases hT0 : T = 0
  · have h := intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq hν).integrableOn hupper
    simpa only [ouGaussianWindow, ouGaussianLimit, hT0, ite_eq_left, mul_zero, neg_zero,
      integral_gaussian_Ioi] using h
  · have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hlower : Tendsto (fun q : ℝ ↦ -(q * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_mul_const_atTop_of_pos hTp).2 tendsto_id)
    have h := intervalIntegral_tendsto_integral
      (integrable_exp_neg_mul_sq hν) hlower hupper
    simpa only [ouGaussianWindow, ouGaussianLimit, ite_eq_right hT0,
      integral_gaussian] using h

/-- The inner SI5 integral after the exact Gaussian change of variable. -/
theorem ouMass_inv_scale (ν T q z : ℝ) (hq : q ≠ 0) :
    ouMass ν q⁻¹ T z = q⁻¹ *
      ∫ v in -(q * T)..q * (z - T), Real.exp (-ν * v ^ 2) := by
  have he (w : ℝ) : -(ν * (w - T) ^ 2 / (q⁻¹) ^ 2) =
      -ν * (q * w - q * T) ^ 2 := by field_simp
  simp only [ouMass, he]
  rw [intervalIntegral.integral_comp_mul_sub (fun v : ℝ ↦ Real.exp (-ν * v ^ 2)) hq]
  simp only [mul_zero, zero_sub, smul_eq_mul, mul_sub]

end
end MindFormal.A699Shared
