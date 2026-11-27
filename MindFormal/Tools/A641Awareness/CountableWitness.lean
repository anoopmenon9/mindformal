import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory

/-- An almost-sure countable family of witnesses contains a fixed witness
whose event is not null. No independence, density or moment is assumed. -/
theorem countable_positive_mass {Ω K : Type*} [MeasurableSpace Ω] [Countable K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : K → Ω → Prop)
    (h : ∀ᵐ ω ∂μ,∃ k,p k ω) : ∃ k,0 < μ {ω | p k ω} := by
  by_contra hn
  have hz (k : K) : μ {ω | p k ω}=0 := le_antisymm
    (le_of_not_gt (fun hp ↦ hn ⟨k,hp⟩)) bot_le
  have hh := measure_iUnion_null hz
  have hfull : μ (⋃ k,{ω | p k ω})=1 := by
    calc
      _=μ univ := measure_congr (by
        filter_upwards [h] with ω hω
        exact propext (iff_true_intro (mem_iUnion.mpr hω)))
      _=1 := measure_univ
  rw [hfull] at hh
  exact one_ne_zero hh

end
end MindFormal.A641Awareness
