import MindFormal.Chapters.Ch07Concepts.ConceptRuns
set_option linter.style.header false
set_option linter.style.whitespace false

/-! CC1.8: the priority-sensitive event inclusions. These statements retain zero-time
atoms, ties and zero horizons. They do not evaluate the independent passage integrals. -/

namespace MindFormal.Concepts.L79
noncomputable section
open Set MeasureTheory
open scoped ENNReal

theorem exclusive_iff_priority {ι : Type*} [LinearOrder ι]
    (t : ι → ℝ≥0∞) (H : ℝ≥0∞) (i : ι) :
    exclusiveFirst t H i ↔ t i ≤ H ∧
      (∀ j, j < i → t i < t j) ∧ (∀ j, i < j → t i ≤ t j) := by
  constructor
  · rintro ⟨hi, ht⟩
    refine ⟨hi, ?_, ?_⟩
    · intro j hj
      rcases ht j (ne_of_lt hj) with h | ⟨_, h⟩
      · exact h
      · exact (lt_asymm hj h).elim
    · intro j hj
      rcases ht j (ne_of_gt hj) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
  · rintro ⟨hi, hbefore, hafter⟩
    refine ⟨hi, fun j hj ↦ ?_⟩
    rcases lt_or_gt_of_ne hj with h | h
    · exact Or.inl (hbefore j h)
    · rcases (hafter j h).lt_or_eq with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨ht, h⟩

theorem exclusive_brackets {ι : Type*} [LinearOrder ι]
    (fast actual slow : ι → ℝ≥0∞) (H : ℝ≥0∞) (i : ι)
    (horder : ∀ j, fast j ≤ actual j ∧ actual j ≤ slow j) :
    ((slow i ≤ H ∧ (∀ j, j < i → slow i < fast j) ∧
      (∀ j, i < j → slow i ≤ fast j)) → exclusiveFirst actual H i) ∧
    (exclusiveFirst actual H i → fast i ≤ H ∧
      (∀ j, j < i → fast i < slow j) ∧ (∀ j, i < j → fast i ≤ slow j)) := by
  constructor
  · rintro ⟨hH, hb, ha⟩
    apply (exclusive_iff_priority actual H i).2
    exact ⟨(horder i).2.trans hH,
      fun j hj ↦ ((horder i).2.trans_lt (hb j hj)).trans_le (horder j).1,
      fun j hj ↦ ((horder i).2.trans (ha j hj)).trans (horder j).1⟩
  · intro hi
    obtain ⟨hH, hb, ha⟩ := (exclusive_iff_priority actual H i).1 hi
    exact ⟨(horder i).1.trans hH,
      fun j hj ↦ ((horder i).1.trans_lt (hb j hj)).trans_le (horder j).2,
      fun j hj ↦ ((horder i).1.trans (ha j hj)).trans (horder j).2⟩

theorem nonexclusive_brackets {ι : Type*}
    (fast actual slow : ι → ℝ≥0∞) (H : ℝ≥0∞) (i : ι)
    (horder : ∀ j, fast j ≤ actual j ∧ actual j ≤ slow j) :
    ((slow i ≤ H ∧ ∀ j, j ≠ i → slow i ≤ fast j) →
      actual i ≤ H ∧ ∀ j, actual i ≤ actual j) ∧
    ((actual i ≤ H ∧ ∀ j, actual i ≤ actual j) →
      fast i ≤ H ∧ ∀ j, j ≠ i → fast i ≤ slow j) := by
  constructor
  · rintro ⟨hH, hj⟩
    refine ⟨(horder i).2.trans hH, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst j; exact le_rfl
    · exact ((horder i).2.trans (hj j hji)).trans (horder j).1
  · rintro ⟨hH, hj⟩
    exact ⟨(horder i).1.trans hH,
      fun j _ ↦ ((horder i).1.trans (hj j)).trans (horder j).2⟩

/-- Transfer two event inclusions on one common enclosure. The failure allowance is
paid once; no independence, continuity, absence of atoms or positive horizon is used. -/
theorem probability_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lo actual hi good : Set Ω)
    (hlo : lo ∩ good ⊆ actual) (hhi : actual ∩ good ⊆ hi) :
    max 0 (μ.real lo - μ.real goodᶜ) ≤ μ.real actual ∧
      μ.real actual ≤ min 1 (μ.real hi + μ.real goodᶜ) := by
  have hl : lo ⊆ actual ∪ goodᶜ := by
    intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl (hlo ⟨hz, hg⟩)
    · exact Or.inr hg
  have hh : actual ⊆ hi ∪ goodᶜ := by
    intro z hz
    by_cases hg : z ∈ good
    · exact Or.inl (hhi ⟨hz, hg⟩)
    · exact Or.inr hg
  have h1 := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le actual goodᶜ)
  have h2 := (measureReal_mono (μ := μ) hh).trans (measureReal_union_le hi goodᶜ)
  have h3 : μ.real actual ≤ 1 := measureReal_le_one
  exact ⟨max_le (measureReal_nonneg) (by linarith), le_min h3 h2⟩

/-- The dependence-free split event: a slow own hit by z and no fast rival hit by z
forces the actual exclusive winner by H. Strict separation works at z=0 and H=0. -/
theorem split_event {ι : Type*} [LinearOrder ι]
    (fast actual slow : ι → ℝ≥0∞) (z H : ℝ≥0∞) (i : ι) (hz : z ≤ H)
    (horder : ∀ j, fast j ≤ actual j ∧ actual j ≤ slow j)
    (hi : slow i ≤ z) (hr : ∀ j, j ≠ i → z < fast j) :
    exclusiveFirst actual H i := by
  refine ⟨((horder i).2.trans hi).trans hz, fun j hj ↦ Or.inl ?_⟩
  exact (((horder i).2.trans hi).trans_lt (hr j hj)).trans_le (horder j).1

end
end MindFormal.Concepts.L79
