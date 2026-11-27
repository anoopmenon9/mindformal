import MindFormal.Tools.ExponentialDose
import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Vector FTC for an absolutely continuous path with an a.e. specified
derivative. It follows by testing every continuous inner-product read. -/
theorem ac_integral_identity {H : ℝ} (hH : 0 ≤ H) (v f : ℝ → E)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (hf : IntervalIntegrable f volume 0 H)
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) H → HasDerivAt v (f t) t) :
    v H - v 0 = ∫ t in (0 : ℝ)..H, f t := by
  apply ext_inner_left ℝ
  intro z
  have hs := (innerSL ℝ z).lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have hi := hs.integral_deriv_eq_sub
  change (∫ t in (0 : ℝ)..H, deriv (fun s ↦ inner ℝ z (v s)) t) =
    inner ℝ z (v H) - inner ℝ z (v 0) at hi
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ H := by
    rw [ae_iff]
    simp
  have he : (∫ t in (0 : ℝ)..H, deriv (fun s ↦ inner ℝ z (v s)) t) =
      ∫ t in (0 : ℝ)..H, inner ℝ z (f t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd, hne] with t hdt hnt hti
    rw [uIoc_of_le hH] at hti
    have hdt' := hdt ⟨hti.1, lt_of_le_of_ne hti.2 hnt⟩
    exact ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t hdt').deriv
  rw [he] at hi
  calc
    _ = inner ℝ z (v H) - inner ℝ z (v 0) := inner_sub_right z _ _
    _ = ∫ t in (0 : ℝ)..H, inner ℝ z (f t) := hi.symm
    _ = _ := (innerSL ℝ z).intervalIntegral_comp_comm hf

/-- Variation of constants for an a.e. linear equation. The forcing
is integrable; no continuity or artificial values at switches are needed. -/
theorem ac_constant_decay {H : ℝ} (hH : 0 ≤ H) (chi : ℝ) (v f : ℝ → E)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (hf : IntervalIntegrable f volume 0 H)
    (hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) H → HasDerivAt v (-chi • v t + f t) t) :
    v H = Real.exp (-chi * H) • v 0 +
      ∫ t in (0 : ℝ)..H, Real.exp (-chi * (H - t)) • f t := by
  have he : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (chi * t)) 0 H := by
    have heq : doseRetention (fun _ : ℝ ↦ -chi) = fun t ↦ Real.exp (chi * t) := by
      funext t
      simp [doseRetention, mul_comm]
    rw [← heq]
    exact doseRetention_ac (continuous_const.intervalIntegrable 0 H)
  let w := fun t ↦ Real.exp (chi * t) • v t
  have hw : AbsolutelyContinuousOnInterval w 0 H := he.fun_smul hv
  have hwf : IntervalIntegrable (fun t ↦ Real.exp (chi * t) • f t) volume 0 H := by
    exact hf.continuousOn_smul (by fun_prop)
  have hdw : ∀ᵐ t, t ∈ Ioo (0 : ℝ) H → HasDerivAt w
      (Real.exp (chi * t) • f t) t := by
    filter_upwards [hd] with t hdt hti
    convert (((hasDerivAt_id' t).const_mul chi).exp).smul (hdt hti) using 1
    first | rfl | module
  have hi := ac_integral_identity hH w _ hw hwf hdw
  have hi' := congrArg (fun z : E ↦ Real.exp (-chi * H) • z) hi
  have hexp : Real.exp (-chi * H) * Real.exp (chi * H) = 1 := by
    rw [← Real.exp_add]
    simp
  have hk : (∫ t in (0 : ℝ)..H, Real.exp (-chi * (H - t)) • f t) =
      Real.exp (-chi * H) • ∫ t in (0 : ℝ)..H, Real.exp (chi * t) • f t := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  dsimp only [w] at hi'
  simp only [smul_sub, smul_smul, hexp, one_smul, mul_zero, Real.exp_zero] at hi'
  rw [hk]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp hi'

end
end MindFormal.A695LearningValue
