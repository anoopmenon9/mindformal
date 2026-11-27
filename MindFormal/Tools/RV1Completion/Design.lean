import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! RV1.11: one instantaneous row in every column, its exact affine
fiber and its full-row-rank inverse. No stack of different learned rows. -/
namespace MindFormal.RV1Completion
noncomputable section
open Matrix Set
open scoped Matrix BigOperators
attribute [local instance] Classical.propDecidable
variable {C K : Type*} [Fintype C] [Fintype K]

omit [Fintype K] in
theorem design_fiber (X : Matrix C K ℝ) (z : K → ℝ) (w₀ : C → ℝ)
    (h₀ : w₀ ᵥ* X = z) :
    {w | w ᵥ* X = z} = {w | ∃ h : C → ℝ, h ᵥ* X = 0 ∧ w = w₀ + h} := by
  ext w
  change w ᵥ* X = z ↔ ∃ h : C → ℝ, h ᵥ* X = 0 ∧ w = w₀+h
  constructor
  · intro hw
    exact ⟨w-w₀,by rw [Matrix.sub_vecMul,hw,h₀,sub_self],by abel⟩
  · rintro ⟨h,hh,rfl⟩
    rw [Matrix.add_vecMul,h₀,hh,add_zero]

variable [DecidableEq C]

theorem gram_unit (X : Matrix C K ℝ) (hrank : X.rank = Fintype.card C) :
    IsUnit (X * X.transpose) := by
  have hr : (X * X.transpose).rank = Fintype.card C := by
    rw [Matrix.rank_self_mul_transpose,hrank]
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  apply (linearIndependent_iff_card_eq_finrank_span).mpr
  simpa only [Set.finrank,← Matrix.rank_eq_finrank_span_row] using hr.symm

def rightInverse (X : Matrix C K ℝ) : Matrix K C ℝ :=
  X.transpose * (X * X.transpose)⁻¹

theorem right_inverse (X : Matrix C K ℝ) (hrank : X.rank = Fintype.card C) :
    X * rightInverse X = 1 := by
  rw [rightInverse,← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit X hrank))

theorem recover_row (X : Matrix C K ℝ) (w : C → ℝ)
    (hrank : X.rank = Fintype.card C) :
    w = (w ᵥ* X) ᵥ* rightInverse X := by
  rw [Matrix.vecMul_vecMul,right_inverse X hrank,Matrix.vecMul_one]

theorem unique_row (X : Matrix C K ℝ) (z : K → ℝ) (w₀ : C → ℝ)
    (h₀ : w₀ ᵥ* X = z) (hrank : X.rank = Fintype.card C) :
    {w | w ᵥ* X = z} = {z ᵥ* rightInverse X} := by
  ext w
  change w ᵥ* X = z ↔ w = z ᵥ* rightInverse X
  constructor
  · intro hw
    simpa only [hw] using recover_row X w hrank
  · intro hw
    have hrec : w₀ = z ᵥ* rightInverse X := by simpa only [h₀] using recover_row X w₀ hrank
    rw [←hrec] at hw
    rw [hw]
    exact h₀

omit [Fintype K] [DecidableEq C] in
/-- Structural restrictions intersect the affine fiber; they do not
silently disappear from the calibrated identified set. -/
theorem constrained_fiber (A : Set (C → ℝ)) (X : Matrix C K ℝ) (z : K → ℝ)
    (w₀ : C → ℝ) (h₀ : w₀ ᵥ* X = z) :
    A ∩ {w | w ᵥ* X = z} = A ∩ {w | ∃ h : C → ℝ, h ᵥ* X = 0 ∧ w = w₀+h} := by
  rw [design_fiber X z w₀ h₀]

end
end MindFormal.RV1Completion
