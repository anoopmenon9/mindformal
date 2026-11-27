import MindFormal.Chapters.Ch07Concepts.CoholdingRamp
import MindFormal.Equations.Variation
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory

/-- Nonnegative full scalar loss makes the C5 propagation kernel a
contraction, without replacing its realized accumulated loss by a constant. -/
theorem rowScalar_integral_bound {γ F : ℝ → ℝ} (hγ : Continuous γ) (hF : Continuous F)
    {H : ℝ} (hH : 0 ≤ H) (hγ₀ : ∀ t ∈ Icc 0 H, 0 ≤ γ t) :
    |rowScalar γ F H| ≤ ∫ t in (0 : ℝ)..H, |F t| := by
  have hk : ∀ t ∈ Icc 0 H, doseKernel γ H t ≤ 1 := by
    intro t ht
    have hI₀ : IntervalIntegrable γ volume 0 t := hγ.intervalIntegrable 0 t
    have hI₁ : IntervalIntegrable γ volume t H := hγ.intervalIntegrable t H
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁
    have htail : 0 ≤ ∫ s in t..H, γ s := intervalIntegral.integral_nonneg ht.2
      (fun s hs ↦ hγ₀ s ⟨ht.1.trans hs.1, hs.2⟩)
    rw [doseKernel, Real.exp_le_one_iff]
    linarith
  rw [rowScalar_quadrature]
  have hcon : Continuous fun t : ℝ ↦ F t * doseKernel γ H t :=
    hF.mul (Real.continuous_exp.comp (continuous_const.add (continuous_primitive hγ)))
  calc
    _ ≤ ∫ t in (0 : ℝ)..H, |F t * doseKernel γ H t| := by
      simpa only [Real.norm_eq_abs, doseKernel] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun t ↦ F t * doseKernel γ H t) hH
    _ ≤ ∫ t in (0 : ℝ)..H, |F t| := by
      apply intervalIntegral.integral_mono_on hH (hcon.abs.intervalIntegrable 0 H)
        (hF.abs.intervalIntegrable 0 H)
      intro t ht
      rw [abs_mul, abs_of_pos (doseKernel_pos γ H t)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hk t ht) (abs_nonneg (F t))

/-- Complete moving-loss C5 comparison, from the same zero row.
Only coefficient and forcing differences are charged. The comparison row
bound is a deterministic ingredient; later calibration derives it explicitly. -/
theorem rowScalar_stability {γ γ' F F' : ℝ → ℝ}
    (hγ : Continuous γ) (hγ' : Continuous γ') (hF : Continuous F) (hF' : Continuous F')
    {H B : ℝ} (hH : 0 ≤ H) (hγ₀ : ∀ t ∈ Icc 0 H, 0 ≤ γ t)
    (hr : ∀ t ∈ Icc 0 H, |rowScalar γ' F' t| ≤ B) :
    |rowScalar γ F H - rowScalar γ' F' H| ≤
      (∫ t in (0 : ℝ)..H, |F t - F' t|) + B * ∫ t in (0 : ℝ)..H, |γ t - γ' t| := by
  let r := rowScalar γ' F'
  let E := fun t ↦ F t - F' t - (γ t - γ' t) * r t
  have hrc : Continuous r := rowScalar_continuous hγ' hF'
  have hE : Continuous E := (hF.sub hF').sub ((hγ.sub hγ').mul hrc)
  have hd (t : ℝ) : HasDerivAt (fun t ↦ rowScalar γ F t - r t)
      (E t - γ t * (rowScalar γ F t - r t)) t := by
    apply ((rowScalar_hasDerivAt hγ hF t).sub (rowScalar_hasDerivAt hγ' hF' t)).congr_deriv
    dsimp only [E, r]
    ring
  have he := writer_variation hH (fun t ↦ rowScalar γ F t - r t) E γ
    (fun t ↦ ∫ s in (0 : ℝ)..t, γ s) (fun t _ ↦ hd t)
    (fun t _ ↦ (hγ.integral_hasStrictDerivAt 0 t).hasDerivAt) (by simp)
    (((Real.continuous_exp.comp (continuous_primitive hγ)).mul hE).intervalIntegrable 0 H)
  have heq : rowScalar γ F H - r H = rowScalar γ E H := by
    simp only [r, rowScalar_zero, sub_self, zero_add] at he
    exact he
  change |rowScalar γ F H - r H| ≤ _
  rw [heq]
  apply (rowScalar_integral_bound hγ hE hH hγ₀).trans
  have hsum : (∫ t in (0 : ℝ)..H, |E t|) ≤
      ∫ t in (0 : ℝ)..H, |F t - F' t| + |γ t - γ' t| * B :=
    intervalIntegral.integral_mono_on hH (hE.abs.intervalIntegrable 0 H)
    (((hF.sub hF').abs.add ((hγ.sub hγ').abs.mul_const B)).intervalIntegrable 0 H)
    (fun t ht ↦ by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr t ht) (abs_nonneg _)))
  have hI : IntervalIntegrable (fun t ↦ |F t - F' t|) volume 0 H :=
    (hF.sub hF').abs.intervalIntegrable 0 H
  have hJ : IntervalIntegrable (fun t ↦ |γ t - γ' t| * B) volume 0 H :=
    ((hγ.sub hγ').abs.mul_const B).intervalIntegrable 0 H
  rw [intervalIntegral.integral_add hI hJ,
    intervalIntegral.integral_mul_const] at hsum
  nlinarith [hsum]

end
end MindFormal.ConceptPreparation
