import MindFormal.Tools.AstraCarried.SmoothCalendar

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Finite primitive coholding windows. The levels are display data for
the paid comparison; the world does not clamp any internal activity. -/
structure Display (K : Type*) (N : ℕ) where
  start : K → ℝ
  finish : K → ℝ
  level : K → Fin N → ℝ
  nonnegative_start : ∀ k, 0 ≤ start k
  ordered : ∀ k, start k ≤ finish k
  nonnegative_level : ∀ k i, 0 ≤ level k i

variable {K : Type*} [Fintype K] {N : ℕ}

def Display.cut (D : Display K N) (k : K × Bool) : ℝ :=
  if k.2 then D.finish k.1 else D.start k.1

def Display.jump (D : Display K N) (k : K × Bool) : Fin N → ℝ :=
  if k.2 then -D.level k.1 else D.level k.1

def Display.signal (D : Display K N) (t : ℝ) (i : Fin N) : ℝ :=
  ∑ k, if D.start k < t ∧ t ≤ D.finish k then D.level k i else 0

omit [Fintype K] in
theorem Display.cuts_nonnegative (D : Display K N) (k : K × Bool) : 0 ≤ D.cut k := by
  rcases k with ⟨k, b⟩
  cases b
  · exact D.nonnegative_start k
  · exact (D.nonnegative_start k).trans (D.ordered k)

theorem Display.signal_steps (D : Display K N) (t : ℝ) (i : Fin N) :
    D.signal t i = Page.stepSignal D.cut D.jump t i := by
  change (∑ k, if D.start k < t ∧ t ≤ D.finish k then D.level k i else 0) =
    ∑ k : K × Bool, Page.stepJump (D.cut k) (D.jump k i) t
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool, Display.cut, Display.jump, Bool.false_eq_true,
    ite_false, ite_true, Pi.neg_apply, Page.stepJump]
  by_cases hs : D.start k < t <;> by_cases hf : D.finish k < t
  · simp [hs, hf, not_le.mpr hf]
  · simp [hs, hf, le_of_not_gt hf]
  · exact False.elim (hs ((D.ordered k).trans_lt hf))
  · simp [hs, hf]

theorem Display.signal_measurable (D : Display K N) : Measurable D.signal := by
  apply Measurable.of_eval
  intro i
  unfold signal
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const

theorem Display.signal_bounds (D : Display K N) {X : ℝ}
    (hX : ∀ i, (∑ k, D.level k i) ≤ X) (t : ℝ) (i : Fin N) :
    D.signal t i ∈ Icc 0 X := by
  constructor
  · exact Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact D.nonnegative_level k i
      · exact le_rfl
  · apply (Finset.sum_le_sum (g := fun k ↦ D.level k i) ?_).trans (hX i)
    intro k _
    split_ifs
    · exact le_rfl
    · exact D.nonnegative_level k i

theorem Display.signal_at (D : Display K N) (k : K) {t : ℝ}
    (hk : D.start k < t ∧ t ≤ D.finish k)
    (ho : ∀ j, j ≠ k → ¬ (D.start j < t ∧ t ≤ D.finish j)) :
    D.signal t = D.level k := by
  classical
  ext i
  change (∑ j, if D.start j < t ∧ t ≤ D.finish j then D.level j i else 0) = _
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j _ hj
    simp [ho j hj]
  · simp

end
end MindFormal.AstraCarried
