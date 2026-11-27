import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Map

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
open MeasureTheory Set
open scoped ENNReal

/-- The complete-record distance premise controls every measurable test,
not just the answer whose obstruction will be concluded. -/
def RecordDistanceBound {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) (changed control : Ω → R) (ε : ℝ≥0∞) : Prop :=
  ∀ s, MeasurableSet s → μ (changed ⁻¹' s) ≤ μ (control ⁻¹' s)+ε

theorem record_coupling_bound {Ω R : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (changed control : Ω → R) (good answer : Set Ω) (interpretation : Set R)
    {ε : ℝ≥0∞} (hbad : μ goodᶜ ≤ ε)
    (hagree : ∀ ω ∈ good, changed ω=control ω)
    (hanswer : answer ⊆ changed ⁻¹' interpretation) :
    μ answer ≤ μ (control ⁻¹' interpretation)+ε := by
  have hsub : answer ⊆ (control ⁻¹' interpretation) ∪ goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · apply Or.inl
      change control ω ∈ interpretation
      rw [← hagree ω hg]
      exact hanswer hω
    · exact Or.inr hg
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))

theorem record_distance_bound {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) (changed control : Ω → R) (answer : Set Ω) (interpretation : Set R)
    {ε : ℝ≥0∞} (hTV : RecordDistanceBound μ changed control ε)
    (hI : MeasurableSet interpretation) (hanswer : answer ⊆ changed ⁻¹' interpretation) :
    μ answer ≤ μ (control ⁻¹' interpretation)+ε :=
  (measure_mono hanswer).trans (hTV interpretation hI)

end MindFormal.A641Practice
