import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The whole event bill is charged on both sides; ties are included only
in the outer event. This lemma is consumed with a constructed native event. -/
theorem clipped_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good lower actual upper : Set Ω) (hg : MeasurableSet good)
    (_hl : MeasurableSet lower) (_ha : MeasurableSet actual) (_hu : MeasurableSet upper)
    (epsilon : ℝ) (mass : 1-epsilon ≤ μ.real good)
    (inner : good ∩ lower ⊆ actual) (outer : good ∩ actual ⊆ upper) :
    max 0 (μ.real lower-epsilon) ≤ μ.real actual ∧
      μ.real actual ≤ min 1 (μ.real upper+epsilon) := by
  have hbad : μ.real goodᶜ ≤ epsilon := by
    have hsum := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hli : lower ⊆ actual ∪ goodᶜ := by
    intro ω hω
    by_cases hωg : ω ∈ good
    · exact Or.inl (inner ⟨hωg,hω⟩)
    · exact Or.inr hωg
  have hau : actual ⊆ upper ∪ goodᶜ := by
    intro ω hω
    by_cases hωg : ω ∈ good
    · exact Or.inl (outer ⟨hωg,hω⟩)
    · exact Or.inr hωg
  have hlow := (measureReal_mono (μ := μ) hli).trans (measureReal_union_le _ _)
  have hupp := (measureReal_mono (μ := μ) hau).trans (measureReal_union_le _ _)
  constructor
  · exact max_le (measureReal_nonneg) (by linarith)
  · exact le_min measureReal_le_one (by linarith)

end
end MindFormal.ContractCompletion
