import MindFormal.Tools.A674GeneralNoise.Roles

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω A : Type*} [Fintype A] [Nonempty A] {C : A → Type*}

def anyTime (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (p : (a : A) × carriers role (cue a) (meaning a)) ↦
    guard role (cue p.1) (m t ω p.1) p.2) (fun _ ↦ 0)

/-- One common time is required. Selecting one carrier per member and
taking the minimum is a finite continuous guard, even when a carrier set is empty. -/
def allTime (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (choice : (a : A) → carriers role (cue a) (meaning a)) ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ guard role (cue a) (m t ω a) (choice a))) (fun _ ↦ 0)

omit [Fintype A] [Nonempty A] in
theorem anyTime_le_iff [Finite A] (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) (ω : Ω)
    (hc : ∀ a i, Continuous fun t ↦ m t ω a i) (H : ℝ≥0) :
    anyTime m role cue meaning ω ≤ H ↔ ∃ t ≤ H, ∃ a,
      (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (m t ω a) := by
  unfold anyTime
  rw [nativeTime_le_iff (fun p : (a : A) × carriers role (cue a) (meaning a) ↦
    guard_continuous role (cue p.1) p.2 (hc p.1)) H]
  simp only [zero_le, true_and, Sigma.exists, Subtype.exists, margin,
    carrierMargin_nonneg, exists_prop]

theorem allTime_le_iff (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) (ω : Ω)
    (hc : ∀ a i, Continuous fun t ↦ m t ω a i) (H : ℝ≥0) :
    allTime m role cue meaning ω ≤ H ↔ ∃ t ≤ H, ∀ a,
      (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (m t ω a) := by
  classical
  unfold allTime
  rw [nativeTime_le_iff (fun choice : (a : A) → carriers role (cue a) (meaning a) ↦
    Continuous.finset_inf'_apply Finset.univ_nonempty
      (fun a _ ↦ guard_continuous role (cue a) (choice a) (hc a))) H]
  simp only [zero_le, true_and, Finset.le_inf'_iff, Finset.mem_univ, forall_const,
    margin, carrierMargin_nonneg]
  constructor
  · rintro ⟨t, ht, choice, h⟩
    exact ⟨t, ht, fun a ↦ ⟨choice a, (choice a).property, h a⟩⟩
  · rintro ⟨t, ht, h⟩
    choose i hi hm using h
    exact ⟨t, ht, (fun a ↦ ⟨i a, hi a⟩), hm⟩

section Measurable
variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

omit [Fintype A] [Nonempty A] in
theorem anyTime_stopping [Finite A] (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a))
    (hm : ∀ a i, StronglyAdapted ℱ (fun t ω ↦ m t ω a i))
    (hc : ∀ ω a i, Continuous fun t ↦ m t ω a i) :
    IsStoppingTime ℱ (anyTime m role cue meaning) := by
  apply isStoppingTime_nativeTime
  · intro p t
    let : MeasurableSpace Ω := ℱ t
    exact (guard_measurable role (cue p.1) p.2 (fun i ↦ (hm p.1 i t).measurable)).stronglyMeasurable
  · intro ω p
    exact guard_continuous role (cue p.1) p.2 (hc ω p.1)
  · exact isStoppingTime_const _ 0

theorem allTime_stopping (m : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a))
    (hm : ∀ a i, StronglyAdapted ℱ (fun t ω ↦ m t ω a i))
    (hc : ∀ ω a i, Continuous fun t ↦ m t ω a i) :
    IsStoppingTime ℱ (allTime m role cue meaning) := by
  classical
  apply isStoppingTime_nativeTime
  · intro choice t
    let : MeasurableSpace Ω := ℱ t
    have h : Measurable[ℱ t] (fun ω ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ guard role (cue a) (m t ω a) (choice a))) := by
      exact (Continuous.finset_inf'_apply Finset.univ_nonempty
        (fun a _ ↦ continuous_apply a)).measurable.comp
          (Measurable.of_eval fun a ↦ guard_measurable role (cue a) (choice a)
            (fun i ↦ (hm a i t).measurable))
    exact h.stronglyMeasurable
  · intro ω choice
    exact Continuous.finset_inf'_apply Finset.univ_nonempty
      (fun a _ ↦ guard_continuous role (cue a) (choice a) (hc ω a))
  · exact isStoppingTime_const _ 0

end Measurable

/-- Fixed correspondences: strict absence on the closed interval rules out
an attained first hit there. Continuity, including at its right endpoint,
is what turns absence into a strict first-time separation. -/
theorem earlier_from_bounds
    (coupled isolated : ℝ≥0 → Ω → (a : A) → C a → ℝ) (role : Role)
    (cue : (a : A) → C a) (meaning : (a : A) → Finset (C a)) (ω : Ω)
    (hc : ∀ a i, Continuous fun t ↦ coupled t ω a i)
    (hi : ∀ a i, Continuous fun t ↦ isolated t ω a i)
    (lower upper : ℝ≥0 → (a : A) → C a → ℝ) (t : ℝ≥0)
    (hl : ∀ a i, lower t a i ≤ coupled t ω a i)
    (hu : ∀ s ≤ t, ∀ a i, isolated s ω a i ≤ upper s a i)
    (ha : ∀ s ≤ t, ∀ a, margin role (cue a) (meaning a) (upper s a) < 0) :
    ((∀ a, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (lower t a)) →
      allTime coupled role cue meaning ω ≤ t ∧
        (t : WithTop ℝ≥0) < anyTime isolated role cue meaning ω) ∧
    ((∃ a, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a) (lower t a)) →
      anyTime coupled role cue meaning ω ≤ t ∧
        (t : WithTop ℝ≥0) < anyTime isolated role cue meaning ω) := by
  have hsolo : (t : WithTop ℝ≥0) < anyTime isolated role cue meaning ω := by
    by_contra hn
    obtain ⟨s, hs, a, h⟩ :=
      (anyTime_le_iff isolated role cue meaning ω hi t).mp (le_of_not_gt hn)
    exact (not_le_of_gt (ha s hs a))
      (h.trans (margin_mono role (cue a) (meaning a) (hu s hs a)))
  constructor
  · intro h
    exact ⟨(allTime_le_iff coupled role cue meaning ω hc t).mpr
      ⟨t, le_rfl, fun a ↦ (h a).trans (margin_mono role (cue a) (meaning a) (hl a))⟩,
      hsolo⟩
  · rintro ⟨a, h⟩
    exact ⟨(anyTime_le_iff coupled role cue meaning ω hc t).mpr
      ⟨t, le_rfl, a, h.trans (margin_mono role (cue a) (meaning a) (hl a))⟩, hsolo⟩

/-- The infimum instrument also applies to changing correspondences.
Its finite infimum need not be an attained read. -/
def eventTime (P : ℝ≥0 → Prop) : WithTop ℝ≥0 :=
  sInf {t | ∃ s : ℝ≥0, t = s ∧ P s}

theorem eventTime_le {P : ℝ≥0 → Prop} {t : ℝ≥0} (h : P t) :
    eventTime P ≤ t :=
  sInf_le ⟨t, rfl, h⟩

end
end MindFormal.A674GeneralNoise
