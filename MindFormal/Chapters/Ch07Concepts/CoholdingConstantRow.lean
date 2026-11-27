import MindFormal.Chapters.Ch07Concepts.CoholdingScalarStability
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory

/-- The exact zero-entry constant-row comparison, derived from the
same scalar quadrature as the finite ramp, not from a supplied bank. -/
theorem rowScalar_constant {γ : ℝ} (hγ : γ ≠ 0) (F t : ℝ) :
    rowScalar (fun _ ↦ γ) (fun _ ↦ F) t = F / γ * (1 - Real.exp (-γ * t)) := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (s * γ) * (F / γ))
      (Real.exp (s * γ) * F) s := by
    apply ((((hasDerivAt_id s).mul_const γ).exp).mul_const (F / γ)).congr_deriv
    simp only [id, mul_comm s γ]
    field_simp
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (s * γ) * F) =
      Real.exp (t * γ) * (F / γ) - F / γ := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * γ) * F).intervalIntegrable 0 t)
  simp only [rowScalar, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hi]
  have he : Real.exp (-(t * γ)) * Real.exp (t * γ) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [show -γ * t = -(t * γ) by ring]
  rw [mul_sub, ← mul_assoc, he]
  ring

theorem rowScalar_constant_bound {γ F H : ℝ} (hγ : 0 < γ) (hF : 0 ≤ F)
    (hH : 0 ≤ H) : |rowScalar (fun _ ↦ γ) (fun _ ↦ F) H| ≤ F / γ := by
  rw [rowScalar_constant hγ.ne']
  have he : Real.exp (-γ * H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hq := div_nonneg hF hγ.le
  rw [abs_of_nonneg (mul_nonneg hq (sub_nonneg.mpr he))]
  nlinarith [Real.exp_pos (-γ * H)]

end
end MindFormal.ConceptPreparation
