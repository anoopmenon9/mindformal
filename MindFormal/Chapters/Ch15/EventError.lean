import MindFormal.Tools.FiniteMargins
set_option linter.style.header false
namespace MindFormal.Transactions
open Set MeasureTheory

/-- Two event inclusions pay their common unresolved event once. -/
theorem event_probability_error {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsFiniteMeasure mu] (A B bad : Set Ω)
    (hAB : A ⊆ B ∪ bad) (hBA : B ⊆ A ∪ bad) :
    |mu.real A - mu.real B| ≤ mu.real bad := by
  have h1 := (measureReal_mono (μ := mu) hAB).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := mu) hBA).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

/-- Agreement on a derived full-path event bounds the native probability error. -/
theorem event_error_on_good {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (A B good : Set Ω)
    (hgm : MeasurableSet good) {epsilon : ℝ} (hmass : 1 - epsilon ≤ mu.real good)
    (same : ∀ z ∈ good, z ∈ A ↔ z ∈ B) :
    |mu.real A - mu.real B| ≤ epsilon := by
  have hb : mu.real goodᶜ ≤ epsilon := by
    have h := probReal_add_probReal_compl (μ := mu) hgm
    linarith
  apply (event_probability_error mu A B goodᶜ ?_ ?_).trans hb
  · intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl ((same z hg).mp hz)
    · exact Or.inr hg
  · intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl ((same z hg).mpr hz)
    · exact Or.inr hg

/-- Subtracting two reads pays the two original errors, with their signs retained. -/
theorem paired_read_error {a b ar br ea eb : ℝ}
    (ha : |a - ar| ≤ ea) (hb : |b - br| ≤ eb) :
    |(a-b)-(ar-br)| ≤ ea+eb := by
  have h := (abs_sub (a-ar) (b-br)).trans (add_le_add ha hb)
  convert h using 1; ring

end MindFormal.Transactions
