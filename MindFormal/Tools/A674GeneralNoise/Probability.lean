import MindFormal.Tools.SequentialEvents

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory

/-- A random reference branch loses the same one certificate price.
No independence of the branch and native noise is required. For a measurable
target this is its ordinary probability; the inequality also holds for outer mass. -/
theorem branch_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good branch target : Set Ω)
    (hg : MeasurableSet good) {q : ℝ} (hq : 1 - q ≤ μ.real good)
    (h : good ∩ branch ⊆ target) :
    max 0 (μ.real branch - q) ≤ μ.real target := by
  have hc : μ.real goodᶜ ≤ q := by
    have hc := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hs : branch ⊆ target ∪ goodᶜ := by
    intro ω hω
    by_cases hh : ω ∈ good
    · exact Or.inl (h ⟨hh, hω⟩)
    · exact Or.inr hh
  apply max_le measureReal_nonneg
  have hu := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  linarith

end
end MindFormal.A674GeneralNoise
