import MindFormal.Tools.A699Shared.OUAsymptotic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Filter Asymptotics
open scoped Topology

theorem ouGaussianLimit_pos {ν T : ℝ} (hν : 0 < ν) : 0 < ouGaussianLimit ν T := by
  have hg : 0 < Real.sqrt (Real.pi / ν) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hν)
  unfold ouGaussianLimit
  split_ifs
  · exact div_pos hg (by norm_num)
  · exact hg

/-- A proved positive leading constant gives the small-noise logarithmic
exponent. This elementary adapter makes the logarithm and nonzero branches
explicit; it assumes no exponent conclusion. -/
theorem exponential_rate_of_scaled_limit (f : ℝ → ℝ) (A C : ℝ) (hC : 0 < C)
    (h : Tendsto (fun χ : ℝ ↦ f χ / χ * Real.exp (-(A / χ ^ 2))) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (f χ)) (𝓝[>] 0) (𝓝 A) := by
  let g := fun χ : ℝ ↦ f χ / χ * Real.exp (-(A / χ ^ 2))
  have hg : Tendsto g (𝓝[>] 0) (𝓝 C) := h
  have hgp : ∀ᶠ χ in 𝓝[>] (0 : ℝ), 0 < g χ := hg.eventually (lt_mem_nhds hC)
  have hlog : Tendsto (fun χ ↦ Real.log (g χ)) (𝓝[>] 0) (𝓝 (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp hg
  have hsq : Tendsto (fun χ : ℝ ↦ χ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), id_eq] using
      (tendsto_id.mono_left inf_le_left : Tendsto (fun χ : ℝ ↦ χ) (𝓝[>] 0) (𝓝 0)).pow 2
  have hsmall : Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log χ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_comm] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < (2 : ℕ))
  have ht := (tendsto_const_nhds (x := A)).add (hsmall.add (hsq.mul hlog))
  simp only [zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [hgp, self_mem_nhdsWithin] with χ hgp hχ
  have hχp : 0 < χ := hχ
  have hfp : 0 < f χ := by
    have hp : 0 < f χ / χ :=
      (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hgp
    simpa only [div_mul_cancel₀ _ hχp.ne'] using mul_pos hp hχp
  have he : Real.log (g χ) = Real.log (f χ) - Real.log χ - A / χ ^ 2 := by
    dsimp only [g]
    rw [Real.log_mul (div_ne_zero hfp.ne' hχp.ne') (Real.exp_ne_zero _),
      Real.log_div hfp.ne' hχp.ne', Real.log_exp]
    ring
  rw [he]
  field_simp
  ring

/-- The exact SI7 logarithmic coefficient, including target zero, proved
from the full double-integral asymptotic. -/
theorem ouMeanPotential_exponential_rate {ν T α x : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    Tendsto (fun χ : ℝ ↦ χ ^ 2 * Real.log (ouMeanPotential ν χ T α x))
      (𝓝[>] 0) (𝓝 (ν * (α - T) ^ 2)) :=
  exponential_rate_of_scaled_limit _ _ _
    (div_pos (ouGaussianLimit_pos hν) (mul_pos hν (sub_pos.mpr hTα)))
    (ouMeanPotential_small_noise hν hT hTα hx hxα)

/-- The full SI7 equivalent, before splitting its full/half Gaussian
constant into the source's two printed prefactors. -/
theorem ouMeanPotential_equivalent {ν T α x : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    (fun χ : ℝ ↦ ouMeanPotential ν χ T α x) ~[𝓝[>] 0]
      (fun χ : ℝ ↦ χ * (ouGaussianLimit ν T / (ν * (α - T))) *
        Real.exp (ν * (α - T) ^ 2 / χ ^ 2)) := by
  let C := ouGaussianLimit ν T / (ν * (α - T))
  have hC : 0 < C := div_pos (ouGaussianLimit_pos hν) (mul_pos hν (sub_pos.mpr hTα))
  have ht := (ouMeanPotential_small_noise hν hT hTα hx hxα).div_const C
  rw [div_self hC.ne'] at ht
  apply isEquivalent_of_tendsto_one
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with χ hχ
  have hχp : 0 < χ := hχ
  dsimp only [Pi.div_apply, C]
  rw [Real.exp_neg]
  field_simp

theorem rate_three_halves {ν : ℝ} (hν : 0 < ν) :
    ν ^ (3 / 2 : ℝ) = ν * Real.sqrt ν := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hν,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- The two evaluated SI7 prefactors, with the reflecting-floor half
factor and the printed `ν^(3/2)` denominator. -/
theorem ouMeanPotential_prefactors {ν α x : ℝ} (hν : 0 < ν)
    (hx : 0 ≤ x) (hxα : x < α) :
    (∀ T : ℝ, 0 < T → T < α →
      (fun χ : ℝ ↦ ouMeanPotential ν χ T α x) ~[𝓝[>] 0]
        (fun χ : ℝ ↦ χ * Real.sqrt Real.pi / (ν ^ (3 / 2 : ℝ) * (α - T)) *
          Real.exp (ν * (α - T) ^ 2 / χ ^ 2))) ∧
      (fun χ : ℝ ↦ ouMeanPotential ν χ 0 α x) ~[𝓝[>] 0]
        (fun χ : ℝ ↦ χ * Real.sqrt Real.pi / (2 * ν ^ (3 / 2 : ℝ) * α) *
          Real.exp (ν * α ^ 2 / χ ^ 2)) := by
  constructor
  · intro T hT hTa
    convert ouMeanPotential_equivalent hν hT.le hTa hx hxα using 1
    funext χ
    simp only [ouGaussianLimit, ite_eq_right hT.ne', Real.sqrt_div Real.pi_pos.le,
      rate_three_halves hν]
    field_simp
  · have ha : 0 < α := hx.trans_lt hxα
    convert ouMeanPotential_equivalent hν (le_refl (0 : ℝ)) ha hx hxα using 1
    funext χ
    simp only [ouGaussianLimit, ite_eq_left, sub_zero, Real.sqrt_div Real.pi_pos.le,
      rate_three_halves hν]
    field_simp

end
end MindFormal.A699Shared
