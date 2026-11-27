import MindFormal.Tools.A699Shared.OUGaussianWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

def gaussianTail (ν u : ℝ) : ℝ := ∫ v in Ioi u, Real.exp (-ν * v ^ 2)
def gaussianMills (ν u : ℝ) : ℝ := Real.exp (ν * u ^ 2) * gaussianTail ν u

theorem gaussianTail_continuous {ν : ℝ} (hν : 0 < ν) : Continuous (gaussianTail ν) := by
  have hg := integrable_exp_neg_mul_sq hν
  have hc : Continuous (fun v : ℝ ↦ Real.exp (-ν * v ^ 2)) := by fun_prop
  have he : gaussianTail ν = fun u ↦ gaussianTail ν 0 -
      ∫ v in (0 : ℝ)..u, Real.exp (-ν * v ^ 2) := by
    funext u
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0 : ℝ)) (b := u)
      hg.integrableOn hg.integrableOn
    dsimp only [gaussianTail]
    linarith
  rw [he]
  apply continuous_const.sub
  exact continuous_iff_continuousAt.mpr fun u ↦
    (hc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt

theorem gaussianMills_continuous {ν : ℝ} (hν : 0 < ν) : Continuous (gaussianMills ν) :=
  (show Continuous (fun u : ℝ ↦ Real.exp (ν * u ^ 2)) by fun_prop).mul
    (gaussianTail_continuous hν)

theorem gaussianMills_nonneg (ν u : ℝ) : 0 ≤ gaussianMills ν u :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

theorem gaussianMills_integrand_integrable {ν u : ℝ} (hν : 0 < ν) (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-2 * ν * u * v - ν * v ^ 2)) (Ioi 0) := by
  have hm : AEStronglyMeasurable
      (fun v : ℝ ↦ Real.exp (-2 * ν * u * v - ν * v ^ 2)) (volume.restrict (Ioi 0)) :=
    (show Continuous (fun v : ℝ ↦ Real.exp (-2 * ν * u * v - ν * v ^ 2)) by
      fun_prop).aestronglyMeasurable
  apply (integrable_exp_neg_mul_sq hν).integrableOn.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg hν.le hu) hv.le]

/-- Translating the Gaussian tail gives its exact damped-exponential
integral. This identity supplies the uniform Mills bounds used at the
target-equals-awareness boundary. -/
theorem gaussianMills_integral {ν u : ℝ} (hν : 0 < ν) (hu : 0 ≤ u) :
    gaussianMills ν u = ∫ v in Ioi (0 : ℝ), Real.exp (-2 * ν * u * v - ν * v ^ 2) := by
  have he (R : ℝ) : (∫ v in (0 : ℝ)..R, Real.exp (-2 * ν * u * v - ν * v ^ 2)) =
      Real.exp (ν * u ^ 2) * ∫ w in u..(u + R), Real.exp (-ν * w ^ 2) := by
    calc
      _ = Real.exp (ν * u ^ 2) *
          ∫ v in (0 : ℝ)..R, Real.exp (-ν * (u + v) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v _
        dsimp only
        rw [← Real.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun v : ℝ ↦ Real.exp (-ν * v ^ 2)) u]
        simp only [add_zero]
  have hleft := intervalIntegral_tendsto_integral_Ioi 0
    (gaussianMills_integrand_integrable hν hu) tendsto_id
  have hright := (intervalIntegral_tendsto_integral_Ioi u
    (integrable_exp_neg_mul_sq hν).integrableOn
    ((tendsto_const_nhds (x := u)).add_atTop tendsto_id)).const_mul (Real.exp (ν * u ^ 2))
  exact (tendsto_nhds_unique (hleft.congr he) hright).symm

end
end MindFormal.A699Shared
