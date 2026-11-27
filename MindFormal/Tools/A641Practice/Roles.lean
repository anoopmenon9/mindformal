import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory Set
variable {S Ω A : Type*} {C : A → Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  [Finite A] [∀ a, Finite (C a)]

/-- Meaning is a disjunction over the complete declared carrier set.
Recognition conjoins the two roles within each mind before aggregation. -/
def roleRecognized (x : S → (a : A) → C a → ℝ) (cue : (a : A) → C a)
    (meaning : (a : A) → Set (C a)) (bar : A → ℝ) (a : A) : Set S :=
  {s | bar a ≤ x s a (cue a) ∧ ∃ j ∈ meaning a, bar a ≤ x s a j}

omit [Finite A] in
theorem role_recognized_measurable (x : S → (a : A) → C a → ℝ)
    (hx : ∀ a j, Measurable (fun s ↦ x s a j)) (cue : (a : A) → C a)
    (meaning : (a : A) → Set (C a)) (bar : A → ℝ) (a : A) :
    MeasurableSet (roleRecognized x cue meaning bar a) := by
  have hm : MeasurableSet {s | ∃ j ∈ meaning a, bar a ≤ x s a j} := by
    classical
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hj : j ∈ meaning a
    · simpa only [hj, true_and] using measurableSet_le measurable_const (hx a j)
    · simp only [hj, false_and, ofPred_false]
      exact MeasurableSet.empty
  exact (measurableSet_le measurable_const (hx a (cue a))).inter hm

/-- Projection of a law on the entire augmented state. No invariant law,
convergence, point balance or equality of time and encounter sampling is
constructed by this purely conditional identity. -/
theorem stationary_role_projection (μ : Measure Ω) (π : Measure S)
    (state : ℝ → Ω → S) (hstate : ∀ t, Measurable (state t))
    (hlaw : ∀ t, Measure.map (state t) μ = π)
    (x : S → (a : A) → C a → ℝ) (hx : ∀ a j, Measurable (fun s ↦ x s a j))
    (cue : (a : A) → C a) (meaning : (a : A) → Set (C a)) (bar : A → ℝ) :
    (∀ t a, μ ((state t) ⁻¹' roleRecognized x cue meaning bar a) =
      π (roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋃ a, roleRecognized x cue meaning bar a) =
      π (⋃ a, roleRecognized x cue meaning bar a)) ∧
    (∀ t, μ ((state t) ⁻¹' ⋂ a, roleRecognized x cue meaning bar a) =
      π (⋂ a, roleRecognized x cue meaning bar a)) := by
  have hr := role_recognized_measurable x hx cue meaning bar
  refine ⟨?_, ?_, ?_⟩
  · intro t a
    rw [← hlaw t, Measure.map_apply (hstate t) (hr a)]
  · intro t
    rw [← hlaw t, Measure.map_apply (hstate t) (MeasurableSet.iUnion hr)]
  · intro t
    rw [← hlaw t, Measure.map_apply (hstate t) (MeasurableSet.iInter hr)]

end
end MindFormal.A641Practice
