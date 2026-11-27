import MindFormal.Chapters.Ch18.PatternChoices
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadPatterns
noncomputable section
open LoadRegions

/-- The five nonconstant partial derivatives of the three declared residuals;
the other four coordinates are constant functions. -/
theorem residual_derivatives (α δ : ℝ) {P : ℝ} (hP : P ≠ 0) :
    HasDerivAt (fun a ↦ logicResidual a P) (-1) α ∧
    HasDerivAt (fun q ↦ logicResidual α q) (-7 * rise 1 3 / (20 * P ^ 2)) P ∧
    HasDerivAt probabilityResidual (-13 * rise 1 3 / (5 * P ^ 2)) P ∧
    HasDerivAt (fun q ↦ utilityResidual q δ) (1 / 100) P ∧
    HasDerivAt (utilityResidual P) (3 / 5) δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert (hasDerivAt_const α (rise 1 3 * (7 / (20 * P) - 1 / 10))).sub
      (hasDerivAt_id α) using 1 <;> norm_num
    rfl
  · convert (((hasDerivAt_const P (7 : ℝ)).div ((hasDerivAt_id P).const_mul 20)
      (mul_ne_zero (by norm_num) hP)).sub_const (1 / 10)).const_mul (rise 1 3)
        |>.sub_const α using 1
    · rfl
    · dsimp
      field_simp
      ring
  · convert (((hasDerivAt_const P (13 : ℝ)).div ((hasDerivAt_id P).const_mul 5)
      (mul_ne_zero (by norm_num) hP)).sub_const (1 / 5)).const_mul (rise 1 3)
        |>.sub_const (2 * rise 1 3 / 3) using 1
    · rfl
    · dsimp
      field_simp
      ring
  · simpa [utilityResidual] using
      (((hasDerivAt_id P).sub_const 4).div_const 100).add_const (3 * δ / 5)
  · change HasDerivAt (fun d ↦ (P - 4) / 100 + 3 * d / 5) (3 / 5) δ
    convert (hasDerivAt_const δ ((P - 4) / 100)).add
      (((hasDerivAt_id δ).const_mul 3).div_const 5) using 1 <;> norm_num
    rfl

/-- The actual partial-derivative matrix in coordinate order (α,P,δ). -/
def jacobian (α P δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![deriv (fun a ↦ logicResidual a P) α, deriv (fun q ↦ logicResidual α q) P,
      deriv (fun _ : ℝ ↦ logicResidual α P) δ],
    ![deriv (fun _ : ℝ ↦ probabilityResidual P) α, deriv probabilityResidual P,
      deriv (fun _ : ℝ ↦ probabilityResidual P) δ],
    ![deriv (fun _ : ℝ ↦ utilityResidual P δ) α, deriv (fun q ↦ utilityResidual q δ) P,
      deriv (utilityResidual P) δ]]

/-- KM1.3: the determinant is the displayed positive number throughout the
positive-pool section, not a derivative of the discrete labels. -/
theorem jacobian_determinant (α δ : ℝ) {P : ℝ} (hP : 0 < P) :
    (jacobian α P δ).det = 39 * rise 1 3 / (25 * P ^ 2) ∧
      0 < (jacobian α P δ).det := by
  obtain ⟨ha, hl, hp, hu, hd⟩ := residual_derivatives α δ hP.ne'
  have he : (jacobian α P δ).det = 39 * rise 1 3 / (25 * P ^ 2) := by
    rw [Matrix.det_fin_three]
    simp only [jacobian, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ha.deriv, hl.deriv, hp.deriv, hu.deriv, hd.deriv, deriv_const]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  have hh : 0 < rise 1 3 := lt_trans (by norm_num) horizon_bounds.1
  positivity

end
end MindFormal.ReadPatterns
