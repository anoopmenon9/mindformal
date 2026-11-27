import MindFormal.Equations.A897NativeProbability.ValueSteering
set_option linter.style.header false

/-! Simultaneous linear output projection control and untouched columns
of the value right inverse. These statements impose no rank condition on
the activity or relation loading. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set Matrix
open scoped BigOperators Matrix NNReal
attribute [local instance] Classical.propDecidable

variable {C K J : Type*} [Fintype C] [Fintype K] [Fintype J]

def outputProjection (ell : C → K → ℝ) (v : C × K → ℝ) (i : C) : ℝ :=
  ∑ b, ell i b * v (i, b)

def projectionLift (ell : C → K → ℝ) (hell : ∀ i, ∃ b, ell i b ≠ 0)
    (p : C → ℝ) (z : C × K) : ℝ :=
  if z.2 = Classical.choose (hell z.1) then
    p z.1 / ell z.1 (Classical.choose (hell z.1)) else 0

omit [Fintype C] in
/-- Each output has its own nonzero linear value projection. A single
full value target therefore realizes every requested projection at once. -/
theorem outputProjection_lift (ell : C → K → ℝ)
    (hell : ∀ i, ∃ b, ell i b ≠ 0) (p : C → ℝ) (i : C) :
    outputProjection ell (projectionLift ell hell p) i = p i := by
  classical
  let b := Classical.choose (hell i)
  have hb : ell i b ≠ 0 := Classical.choose_spec (hell i)
  unfold outputProjection
  rw [Finset.sum_eq_single b]
  · simp only [projectionLift, b, ite_true]
    exact mul_div_cancel₀ _ hb
  · intro c _ hcb
    have hcb' : c ≠ Classical.choose (hell i) := hcb
    simp only [projectionLift, hcb', ite_false, mul_zero]
  · simp

/-- A low projection controls the native affine score uniformly over
the R2 activity interval. No bound on the causal input appears. -/
theorem affine_output_low {a x C p bar δ : ℝ} (ha : 0 ≤ a) (hx : x ≤ C)
    (hp : p ≤ bar - δ - a * C) : a * x + p ≤ bar - δ := by
  have hm := mul_le_mul_of_nonneg_left hx ha
  linarith

theorem affine_output_high {a x p bar δ : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hp : bar + δ ≤ p) : bar + δ ≤ a * x + p := by
  linarith [mul_nonneg ha hx]

variable {V Λ : Type*} {n : ℕ} [Fintype V] [Fintype Λ]

/-- A driver column absent from the native value loading is absent from
the constructed right-inverse control, even for a rectangular loading. -/
theorem valueControl_zero_column (d : MindDriftData C n V Λ)
    (σv : Matrix (ValueIndex C n V) J ℝ) (j : J) (hj : ∀ i, σv i j = 0)
    (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ) (s : MindState C n V Λ) :
    valueControl d σv velocity u q s j = 0 := by
  classical
  simp only [valueControl, Matrix.mulVec, dotProduct, RV1Completion.rightInverse,
    Matrix.mul_apply, Matrix.transpose_apply, hj, zero_mul, Finset.sum_const_zero]

theorem boundedValueControl_zero_column (d : MindDriftData C n V Λ)
    (σv : Matrix (ValueIndex C n V) J ℝ) (j : J) (hj : ∀ i, σv i j = 0)
    (k : ℝ≥0) (velocity : ValueIndex C n V → ℝ) (u q : C → ℝ)
    (s : MindState C n V Λ) : boundedValueControl d σv k velocity u q s j = 0 :=
  valueControl_zero_column _ σv j hj _ _ _ _

end
end MindFormal.A897NativeProbability
