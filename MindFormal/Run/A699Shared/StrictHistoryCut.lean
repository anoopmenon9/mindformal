import MindFormal.Run.HistoryCut
import MindFormal.Run.GroupReplayClocks
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory RetainedClock
attribute [local instance] Classical.propDecidable

/-- The response part of a finite chronological history: events at the
cut belong to this part and have elapsed time zero. The preparatory part
is the existing strict `actionPast`, so no onset event is deleted. -/
def onsetHistory {C : Type*} (c : ℝ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ shiftActionSlot (-c) (h.val (nextIndex (actionPast c h) + k)), by
    obtain ⟨n, hn⟩ := h.property
    exact ⟨n, fun k hk ↦ by
      dsimp only
      rw [hn _ (by omega)]
      rfl⟩⟩

theorem strictPast_slot {C : Type*} (c : ℝ) (h : FiniteActionHistory C) (k : ℕ) (i : C) :
    ((actionPast c h).val k).2 = .inl i ↔ (h.val k).1 < c ∧ (h.val k).2 = .inl i := by
  by_cases ht : (h.val k).1 < c <;> simp [actionPast, ht, emptyActionSlot]

theorem strictPast_occupied {C : Type*} (c : ℝ) (h : FiniteActionHistory C)
    {k : ℕ} {i : C} (hi : ((actionPast c h).val k).2 = .inl i) :
    (actionPast c h).val k = h.val k := by
  simp [actionPast, ((strictPast_slot c h k i).mp hi).1]

theorem onsetHistory_slot {C : Type*} (c : ℝ) (h : FiniteActionHistory C) (k : ℕ) (i : C) :
    ((onsetHistory c h).val k).2 = .inl i ↔
      (h.val (nextIndex (actionPast c h) + k)).2 = .inl i := by
  cases he : (h.val (nextIndex (actionPast c h) + k)).2 <;>
    simp [onsetHistory, shiftActionSlot, he, emptyActionSlot]

theorem onsetHistory_time {C : Type*} (c : ℝ) (h : FiniteActionHistory C)
    {k : ℕ} {i : C} (hi : ((onsetHistory c h).val k).2 = .inl i) :
    ((onsetHistory c h).val k).1 = -c + (h.val (nextIndex (actionPast c h) + k)).1 := by
  simp [onsetHistory, shiftActionSlot, (onsetHistory_slot c h k i).mp hi]

theorem after_strictPast {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) {k : ℕ}
    (hk : nextIndex (actionPast c h) ≤ k) {i : C} (hi : (h.val k).2 = .inl i) :
    c ≤ (h.val k).1 := by
  by_contra ht
  have hs := (strictPast_slot c h k i).mpr ⟨lt_of_not_ge ht, hi⟩
  rw [chronological_after_next (actionPast_chronological hh c) hk] at hs
  contradiction

/-- The strict past and zero-inclusive response are both chronological,
and every response time is nonnegative. This version implements RD6's
onset convention; closed-cut composition remains a separate installed API. -/
theorem strict_onset_valid {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) :
    ChronologicalHistory (actionPast c h) ∧
      (∀ k i, ((actionPast c h).val k).2 = .inl i → ((actionPast c h).val k).1 < c) ∧
      ChronologicalHistory (onsetHistory c h) := by
  have nonneg (k : ℕ) (i : C) (hi : ((onsetHistory c h).val k).2 = .inl i) :
      0 ≤ ((onsetHistory c h).val k).1 := by
    rw [onsetHistory_time c h hi]
    have ht := after_strictPast hh c (Nat.le_add_right _ _) ((onsetHistory_slot c h k i).mp hi)
    linarith
  refine ⟨actionPast_chronological hh c, ?_, ⟨nonneg, ?_, ?_, ?_⟩⟩
  · intro k i hi
    rw [strictPast_occupied c h hi]
    exact ((strictPast_slot c h k i).mp hi).1
  · intro k l i j hkl hi hj
    rw [onsetHistory_time c h hi, onsetHistory_time c h hj]
    have ht := hh.2.1 _ _ i j (show nextIndex (actionPast c h) + k <
      nextIndex (actionPast c h) + l by omega)
      ((onsetHistory_slot c h k i).mp hi) ((onsetHistory_slot c h l j).mp hj)
    linarith
  · intro k l j hkl hj
    obtain ⟨i, hi⟩ := hh.2.2.1 _ _ j (show nextIndex (actionPast c h) + k <
      nextIndex (actionPast c h) + l by omega) ((onsetHistory_slot c h l j).mp hj)
    exact ⟨i, (onsetHistory_slot c h k i).mpr hi⟩
  · intro k hi
    cases he : (h.val (nextIndex (actionPast c h) + k)).2 with
    | inl i => simp [onsetHistory, shiftActionSlot, he] at hi
    | inr u => simp [onsetHistory, shiftActionSlot, he]

/-- Actual split and append are inverse slot by slot, including a mark
exactly at onset and the canonical no-act slots. No outgoing-history
identity is supplied by the consumer. -/
theorem joinHistory_strict_onset {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) :
    joinHistory c (actionPast c h) (onsetHistory c h) = h := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex (actionPast c h)
  · have hn := nextIndex_minimal (actionPast c h) hk
    obtain ⟨i, hi⟩ : ∃ i, ((actionPast c h).val k).2 = .inl i := by
      cases he : ((actionPast c h).val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (hn he)
    simpa only [joinHistory, hk, ite_true] using strictPast_occupied c h hi
  · simp only [joinHistory, hk, ite_false, onsetHistory,
      Nat.add_sub_of_le (le_of_not_gt hk)]
    cases he : (h.val k).2 with
    | inl i =>
      simp only [shiftActionSlot, he, add_neg_cancel_left]
      exact Prod.ext rfl he.symm
    | inr u =>
      have hc := hh.2.2.2 k (by cases u; exact he)
      simp [shiftActionSlot, hc, emptyActionSlot]

theorem shiftActionSlot_measurable {N : ℕ} :
    Measurable (fun p : ℝ × ActionSlot (Fin N) ↦ shiftActionSlot p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × ActionSlot (Fin N) ↦
      if p.2.2 = .inr () then emptyActionSlot (Fin N) else (p.1 + p.2.1, p.2.2)) :=
    measurable_const.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
      ((measurable_fst.add measurable_snd.fst).prodMk measurable_snd.snd)
  convert hm using 1
  funext p
  cases he : p.2.2 with
  | inl i => simp [shiftActionSlot, he]
  | inr u => cases u; simp [shiftActionSlot, he]

/-- The strict cut is jointly measurable in the cut time and actual
finite history, including its random number of occupied slots. -/
theorem onsetHistory_measurable {N : ℕ} :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ onsetHistory p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have hn := (nextIndex_measurable (N := N)).comp actionPast_measurable
  have hs := (history_slot_measurable (C := Fin N)).comp
    (measurable_snd.prodMk (hn.add_const k))
  exact shiftActionSlot_measurable.comp (measurable_fst.neg.prodMk hs)

/-- The actual append map is measurable on its full ambient space. Its
decoder identity above is proved only for genuine chronological records;
measurability never assumes that identity as data. -/
theorem joinHistory_measurable {N : ℕ} :
    Measurable (fun p : (ℝ × FiniteActionHistory (Fin N)) × FiniteActionHistory (Fin N) ↦
      joinHistory p.1.1 p.1.2 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have hn := (nextIndex_measurable (N := N)).comp
    (measurable_fst.snd : Measurable (fun p :
      (ℝ × FiniteActionHistory (Fin N)) × FiniteActionHistory (Fin N) ↦ p.1.2))
  have hp : Measurable (fun p :
      (ℝ × FiniteActionHistory (Fin N)) × FiniteActionHistory (Fin N) ↦ p.1.2.val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_fst.snd)
  have hf : Measurable (fun p :
      (ℝ × FiniteActionHistory (Fin N)) × FiniteActionHistory (Fin N) ↦
        p.2.val (k - nextIndex p.1.2)) :=
    (history_slot_measurable (C := Fin N)).comp
      (measurable_snd.prodMk (measurable_const.sub hn))
  exact hp.ite (measurableSet_lt measurable_const hn)
    (shiftActionSlot_measurable.comp (measurable_fst.fst.prodMk hf))

end
end MindFormal.A699Shared
