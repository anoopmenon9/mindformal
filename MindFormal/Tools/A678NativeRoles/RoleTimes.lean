import MindFormal.Tools.A674GeneralNoise.Times
import MindFormal.Tools.A674GeneralNoise.Probability
import MindFormal.Tools.ContinuousReadEvents

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A678NativeRoles
noncomputable section
open Set MeasureTheory A674GeneralNoise
open scoped NNReal

/-- A finite first-time comparison can be witnessed at a finite deadline.
No attainment at an infinite time is asserted. -/
theorem earlier_iff_deadline (T U : WithTop ℝ≥0) :
    T < U ↔ ∃ s : ℝ≥0, T ≤ s ∧ (s : WithTop ℝ≥0) < U := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    exact ⟨s, by rw [hs], by simpa only [hs] using h⟩
  · rintro ⟨s, hs, hu⟩
    exact hs.trans_lt hu

/-- Changing interpretations need not attain their infimum at a closed
deadline. Strict comparisons still have an actual earlier read witness. -/
theorem changing_time_lt_iff (P : ℝ≥0 → Prop) (U : WithTop ℝ≥0) :
    eventTime P < U ↔ ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < U ∧ P t := by
  rw [eventTime, sInf_lt_iff]
  constructor
  · rintro ⟨s, ⟨t, rfl, ht⟩, hu⟩
    exact ⟨t, hu, ht⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ⟨t, rfl, hp⟩, ht⟩

/-- The existential witness is an actual common time, rather than a list
of different individual first visits. -/
theorem earlier_any_iff {Ω A : Type*} [Finite A] {C : A → Type*}
    (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) (ω : Ω)
    (hc : ∀ a i, Continuous fun t ↦ m t ω a i) (U : WithTop ℝ≥0) :
    anyTime m role cue meaning ω < U ↔ ∃ t : ℝ≥0,
      (t : WithTop ℝ≥0) < U ∧ ∃ a,
        (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (m t ω a) := by
  rw [earlier_iff_deadline]
  constructor
  · rintro ⟨s, hs, hu⟩
    obtain ⟨t, ht, a, ha⟩ := (anyTime_le_iff m role cue meaning ω hc s).mp hs
    exact ⟨t, (WithTop.coe_le_coe.mpr ht).trans_lt hu, a, ha⟩
  · rintro ⟨t, ht, a, ha⟩
    exact ⟨t, (anyTime_le_iff m role cue meaning ω hc t).mpr ⟨t, le_rfl, a, ha⟩, ht⟩

theorem earlier_all_iff {Ω A : Type*} [Fintype A] [Nonempty A] {C : A → Type*}
    (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) (ω : Ω)
    (hc : ∀ a i, Continuous fun t ↦ m t ω a i) (U : WithTop ℝ≥0) :
    allTime m role cue meaning ω < U ↔ ∃ t : ℝ≥0,
      (t : WithTop ℝ≥0) < U ∧ ∀ a,
        (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (m t ω a) := by
  rw [earlier_iff_deadline]
  constructor
  · rintro ⟨s, hs, hu⟩
    obtain ⟨t, ht, ha⟩ := (allTime_le_iff m role cue meaning ω hc s).mp hs
    exact ⟨t, (WithTop.coe_le_coe.mpr ht).trans_lt hu, ha⟩
  · rintro ⟨t, ht, ha⟩
    exact ⟨t, (allTime_le_iff m role cue meaning ω hc t).mpr ⟨t, le_rfl, ha⟩, ht⟩

/-- The necessary classification gives the upper probability bound with
the same certificate price. Independence and a second failure bill are absent. -/
theorem upper_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good possible target : Set Ω)
    (hg : MeasurableSet good) {q : ℝ} (hq : 1 - q ≤ μ.real good)
    (h : good ∩ target ⊆ possible) :
    μ.real target ≤ min 1 (μ.real possible + q) := by
  have hc : μ.real goodᶜ ≤ q := by
    have he := probReal_add_probReal_compl (μ := μ) hg
    linarith
  apply le_min measureReal_le_one
  have hs : target ⊆ possible ∪ goodᶜ := by
    intro ω hω
    by_cases hh : ω ∈ good
    · exact Or.inl (h ⟨hh, hω⟩)
    · exact Or.inr hh
  have hu := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  linarith

end
end MindFormal.A678NativeRoles
