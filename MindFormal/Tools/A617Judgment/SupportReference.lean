import MindFormal.Tools.A617Judgment.SupportPolynomials
import MindFormal.Tools.A595Paper.RowComparison
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def rowBound (A : Matrix I I ℝ) : ℝ := ‖fun i ↦ ∑ j,|A i j|‖

omit [DecidableEq I] in
theorem rowBound_nonneg (A : Matrix I I ℝ) : 0 ≤ rowBound A := by
  classical
  exact norm_nonneg _

omit [DecidableEq I] in
theorem rowBound_apply (A : Matrix I I ℝ) (i : I) : ∑ j,|A i j| ≤ rowBound A := by
  classical
  exact
  (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,rowBound] using
    (norm_le_pi_norm (fun i ↦ ∑ j,|A i j|) i))

omit [DecidableEq I] in
theorem mulVec_norm_le (A : Matrix I I ℝ) (z : I → ℝ) :
    ‖A *ᵥ z‖ ≤ rowBound A*‖z‖ := by
  classical
  exact
  A595Paper.row_operator_bound A z (rowBound_nonneg A) (rowBound_apply A)

def referenceCeiling (A : Matrix I I ℝ) (b : I → ℝ) (T : ℝ) : ℝ :=
  T*‖b‖*Real.exp (rowBound A*T)

omit [DecidableEq I] in
theorem referenceCeiling_nonneg (A : Matrix I I ℝ) (b : I → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ referenceCeiling A b T := by
  classical unfold referenceCeiling; positivity

theorem reference_norm_le (A : Matrix I I ℝ) (b : I → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ‖matrixLearningCoordinates A 1 b t‖ ≤ referenceCeiling A b T := by
  let y := matrixLearningCoordinates A 1 b
  let f := fun s ↦ b-A *ᵥ y s
  have hy : Continuous y := matrixLearningCoordinates_continuous A 1 b
  have hf : Continuous f := by
    apply continuous_const.sub
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hy)
  have he := nonlinear_acquisition_comparison hT (rowBound_nonneg A) (norm_nonneg b)
    (le_refl 0) (le_refl 0) y f (fun _ ↦ 0) (fun _ ↦ 0) hy
    (hf.intervalIntegrable 0 T) (by
      intro t ht
      exact (norm_sub_le _ _).trans (by linarith [mulVec_norm_le A (y t)]))
    (by simp) (by simp) (by
      intro t ht
      simpa only [add_zero,one_smul] using matrixLearningCoordinates_integral A 1 b t)
  intro t ht
  have hex : Real.exp (rowBound A*t) ≤ Real.exp (rowBound A*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (rowBound_nonneg A))
  exact (he t ht).trans (by
    simpa only [add_zero,referenceCeiling] using
      mul_le_mul_of_nonneg_left hex (mul_nonneg hT (norm_nonneg b)))

theorem reference_variation_le (A : Matrix I I ℝ) (b : I → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (i : I) :
    (∫ s in 0..T, |deriv (fun t ↦ matrixLearningCoordinates A 1 b t i) s|) ≤
      T*(‖b‖+rowBound A*referenceCeiling A b T) := by
  let y := matrixLearningCoordinates A 1 b
  have hd (s : ℝ) : deriv (fun t ↦ y t i) s=(b-A *ᵥ y s) i := by
    simpa only [one_smul] using
      ((hasDerivAt_pi.mp (matrixLearningCoordinates_ode A 1 b s)) i).deriv
  have hi := (matrixLearningCoordinates_ac A 1 b T i).intervalIntegrable_deriv.abs
  calc
    _ ≤ ∫ _s in 0..T, (‖b‖+rowBound A*referenceCeiling A b T) := by
      apply intervalIntegral.integral_mono_on hT hi intervalIntegrable_const
      intro s hs
      rw [hd]
      calc
        _ ≤ ‖b-A *ᵥ y s‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (b-A *ᵥ y s) i
        _ ≤ ‖b‖+‖A *ᵥ y s‖ := norm_sub_le _ _
        _ ≤ ‖b‖+rowBound A*referenceCeiling A b T := add_le_add le_rfl
          ((mulVec_norm_le A (y s)).trans
            (mul_le_mul_of_nonneg_left (reference_norm_le A b hT s hs) (rowBound_nonneg A)))
    _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

end
end MindFormal.A617Judgment.SupportLearning
