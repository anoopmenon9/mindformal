import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
open MeasureTheory Set

/-- Remove only a null exceptional set, preserving a previously derived
finite certificate's probability bill. -/
theorem event_with_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {good : Set Ω} (hm : MeasurableSet good) {P : Ω → Prop} (hp : ∀ᵐ ω ∂μ, P ω) :
    ∃ refined : Set Ω, MeasurableSet refined ∧ refined ⊆ good ∧
      μ refined = μ good ∧ ∀ ω ∈ refined, P ω := by
  obtain ⟨bad, hsub, hb, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  refine ⟨good \ bad, hm.diff hb, sdiff_subset, ?_, ?_⟩
  · exact measure_sdiff_null' (measure_inter_null_of_null_right good hzero)
  · intro ω hω
    by_contra hn
    exact hω.2 (hsub hn)

end MindFormal.A617Choice
