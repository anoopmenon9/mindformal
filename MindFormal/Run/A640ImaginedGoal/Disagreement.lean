import MindFormal.Run.GroupsWorld.ClockStops
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {C : Type*}

def eventTime (p : ActionSlot C) : WithTop ℝ≥0 := if SlotFull p then slotTime p else ⊤

def visible (t : ℝ≥0) (p : ActionSlot C) : ActionSlot C :=
  if SlotFull p ∧ slotTime p ≤ t then p else emptyActionSlot C

def differentTime (p q : ActionSlot C) : WithTop ℝ≥0 :=
  if p = q then ⊤ else min (eventTime p) (eventTime q)

theorem eventTime_le (p : ActionSlot C) (t : ℝ≥0) :
    eventTime p ≤ t ↔ SlotFull p ∧ slotTime p ≤ t := by
  unfold eventTime
  split_ifs with hp
  · simp only [hp, true_and]
  · constructor
    · intro h
      exact False.elim ((not_le_of_gt (WithTop.coe_lt_top t)) h)
    · intro h
      exact False.elim (hp h.1)

theorem visible_full (p : ActionSlot C) (t : ℝ≥0) :
    SlotFull (visible t p) ↔ SlotFull p ∧ slotTime p ≤ t := by
  unfold visible
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ h.1⟩
  · constructor
    · intro hf
      exact False.elim (hf rfl)
    · intro hp
      exact False.elim (h hp)

theorem differentTime_le (p q : ActionSlot C) (t : ℝ≥0) :
    differentTime p q ≤ t ↔ visible t p ≠ visible t q := by
  by_cases hpq : p = q
  · subst q
    simp only [differentTime, ite_true, ne_eq, not_true_eq_false, iff_false]
    exact not_le_of_gt (WithTop.coe_lt_top t)
  · have hnP : SlotFull p → p ≠ emptyActionSlot C := by
      intro hp he
      exact hp (congrArg Prod.snd he)
    have hnQ : SlotFull q → q ≠ emptyActionSlot C := by
      intro hq he
      exact hq (congrArg Prod.snd he)
    rw [differentTime, ite_eq_right hpq, min_le_iff, eventTime_le, eventTime_le]
    by_cases hp : SlotFull p ∧ slotTime p ≤ (t : WithTop ℝ≥0) <;>
      by_cases hq : SlotFull q ∧ slotTime q ≤ (t : WithTop ℝ≥0)
    · simp only [hp, hq, or_self, visible, true_and, ite_true, true_iff]
      exact hpq
    · simp only [hp, hq, or_false, visible, true_and, ite_true, ite_false, true_iff]
      exact hnP hp.1
    · simp only [hp, hq, false_or, visible, true_and, ite_true, ite_false, true_iff]
      exact Ne.symm (hnQ hq.1)
    · simp only [hp, hq, or_self, visible, ite_false, ne_eq, not_true_eq_false]

theorem censor_visible (r : FiniteActionHistory C) (hr : ChronologicalHistory r)
    (t : ℝ≥0) (j : ℕ) : (censorHistory t r).val j = visible t (r.val j) := by
  rw [censorHistory_val]
  by_cases hf : SlotFull (r.val j)
  · simp only [visible, hf, true_and]
  · have hl : (r.val j).2 = Sum.inr () := not_not.mp hf
    have he := hr.2.2.2 j hl
    simp [he, visible, SlotFull, emptyActionSlot, slotTime]

def firstDifference (cap : ℕ) (r s : FiniteActionHistory C) : WithTop ℝ≥0 :=
  (Finset.range cap).inf fun j ↦ differentTime (r.val j) (s.val j)

theorem firstDifference_le (cap : ℕ) (r s : FiniteActionHistory C)
    (hr : ChronologicalHistory r) (hs : ChronologicalHistory s) (t : ℝ≥0) :
    firstDifference cap r s ≤ t ↔ ∃ j < cap,
      (censorHistory t r).val j ≠ (censorHistory t s).val j := by
  rw [firstDifference, Finset.inf_le_iff (WithTop.coe_lt_top t)]
  simp only [Finset.mem_range, differentTime_le, censor_visible r hr, censor_visible s hs]

theorem past_before_difference (cap : ℕ) (r s : FiniteActionHistory C)
    (hr : ChronologicalHistory r) (hs : ChronologicalHistory s)
    (hrcap : ∀ j, cap ≤ j → r.val j = emptyActionSlot C)
    (hscap : ∀ j, cap ≤ j → s.val j = emptyActionSlot C)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ firstDifference cap r s) :
    actionPast t r = actionPast t s := by
  apply Subtype.ext
  funext j
  by_cases hj : j < cap
  · have hd : (t : WithTop ℝ≥0) ≤ differentTime (r.val j) (s.val j) :=
      ht.trans (Finset.inf_le (Finset.mem_range.mpr hj))
    by_cases he : r.val j = s.val j
    · simp [actionPast, he]
    · rw [differentTime, ite_eq_right he] at hd
      have hp := hd.trans (min_le_left _ _)
      have hq := hd.trans (min_le_right _ _)
      have empty_past (p : ActionSlot C) (hc : ¬SlotFull p → p = emptyActionSlot C)
          (hpos : SlotFull p → 0 ≤ p.1)
          (h : (t : WithTop ℝ≥0) ≤ eventTime p) :
          (if p.1 < (t : ℝ) then p else emptyActionSlot C) = emptyActionSlot C := by
        by_cases hf : SlotFull p
        · rw [eventTime, ite_eq_left hf] at h
          have hn : ¬p.1 < (t : ℝ) := by
            intro hl
            have hh : (t : ℝ) ≤ p.1 := by
              have hh := WithTop.coe_le_coe.mp h
              change t ≤ p.1.toNNReal at hh
              have hhc : (t : ℝ) ≤ (p.1.toNNReal : ℝ) := by exact_mod_cast hh
              simpa [Real.toNNReal_of_nonneg (hpos hf)] using hhc
            exact (not_lt_of_ge hh) hl
          simp [hn]
        · rw [hc hf]
          simp
      have hc (p : FiniteActionHistory C) (hp : ChronologicalHistory p)
          (hn : ¬SlotFull (p.val j)) : p.val j = emptyActionSlot C := by
        have hl := not_not.mp hn
        exact hp.2.2.2 j hl
      have hpos (p : FiniteActionHistory C) (hp : ChronologicalHistory p)
          (hf : SlotFull (p.val j)) : 0 ≤ (p.val j).1 := by
        cases hl : (p.val j).2 with
        | inl c => exact hp.1 j c hl
        | inr z => exact False.elim (hf (by cases z; exact hl))
      exact (empty_past _ (hc r hr) (hpos r hr) hp).trans
        (empty_past _ (hc s hs) (hpos s hs) hq).symm
  · simp [actionPast, hrcap j (Nat.le_of_not_gt hj), hscap j (Nat.le_of_not_gt hj)]

end
end MindFormal.A640ImaginedGoal
