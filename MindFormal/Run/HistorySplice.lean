import MindFormal.Run.ResidualSearchShift
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set RetainedClock
attribute [local instance] Classical.propDecidable

/-- Drop a specified number of slots. Finite support is preserved. -/
def dropHistory {C : Type*} (h : FiniteActionHistory C) (d : ℕ) : FiniteActionHistory C :=
  ⟨fun k ↦ h.val (d + k), by
    obtain ⟨n, hn⟩ := h.property
    exact ⟨n, fun k hk ↦ hn _ (by omega)⟩⟩

/-- Translate occupied slots and keep the canonical empty marker. -/
def shiftActionSlot {C : Type*} (c : ℝ) (p : ActionSlot C) : ActionSlot C :=
  match p.2 with
  | .inl i => (c + p.1, .inl i)
  | .inr _ => emptyActionSlot C

/-- Join a closed prefix to a future record, translating future times.
The append position is the first empty prefix slot, not a supplied index. -/
def joinHistory {C : Type*} (c : ℝ) (past future : FiniteActionHistory C) :
    FiniteActionHistory C :=
  ⟨fun k ↦ if k < nextIndex past then past.val k
    else shiftActionSlot c (future.val (k - nextIndex past)), by
    obtain ⟨n, hn⟩ := future.property
    refine ⟨nextIndex past + n, fun k hk ↦ ?_⟩
    simp only [show ¬k < nextIndex past by omega, ite_false]
    rw [hn _ (by omega)]
    rfl⟩

/-- Every slot after the first empty one of a chronological history is
the canonical empty slot. -/
theorem chronological_after_next {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) {k : ℕ} (hk : nextIndex h ≤ k) :
    h.val k = emptyActionSlot C := by
  cases he : (h.val k).2 with
  | inr u => exact hh.2.2.2 k (by cases u; exact he)
  | inl i =>
    by_cases hk' : k = nextIndex h
    · subst k; rw [nextIndex_empty h] at he; contradiction
    · obtain ⟨j, hj⟩ := hh.2.2.1 (nextIndex h) k i (by omega) he
      rw [nextIndex_empty h] at hj
      contradiction

/-- The first occupied slot precedes every later occupied slot. -/
theorem chronological_first_le {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) {k : ℕ} {i : C} (hi : (h.val k).2 = .inl i) :
    (h.val 0).1 ≤ (h.val k).1 := by
  by_cases hk : k = 0
  · subst k; rfl
  · obtain ⟨j, hj⟩ := hh.2.2.1 0 k i (by omega) hi
    exact (hh.2.1 0 k j i (by omega) hj hi).le

/-- Before the first act, a chronological strict-past record is empty. -/
theorem actionPast_empty_of_first {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (t : ℝ) (ht : t ≤ (h.val 0).1) :
    actionPast t h = emptyHistory C := by
  apply Subtype.ext
  funext k
  cases he : (h.val k).2 with
  | inr u =>
    have hc := hh.2.2.2 k (by cases u; exact he)
    simp [actionPast, hc, emptyHistory, emptyActionSlot]
  | inl i =>
    have hk := ht.trans (chronological_first_le hh he)
    simp [actionPast, not_lt.mpr hk, emptyHistory]

/-- Erasing acts at or after a time preserves chronology, the occupied
prefix and canonical empty slots. The cut time may be any real number. -/
theorem actionPast_chronological {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (t : ℝ) : ChronologicalHistory (actionPast t h) := by
  have slot (k : ℕ) (i : C) : ((actionPast t h).val k).2 = .inl i ↔
      (h.val k).1 < t ∧ (h.val k).2 = .inl i := by
    by_cases hk : (h.val k).1 < t <;> simp [actionPast, hk, emptyActionSlot]
  have time (k : ℕ) (i : C) (hi : ((actionPast t h).val k).2 = .inl i) :
      ((actionPast t h).val k).1 = (h.val k).1 := by
    simp [actionPast, (slot k i).mp hi |>.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i hi
    rw [time k i hi]
    exact hh.1 k i ((slot k i).mp hi).2
  · intro k l i j hkl hi hj
    rw [time k i hi, time l j hj]
    exact hh.2.1 k l i j hkl ((slot k i).mp hi).2 ((slot l j).mp hj).2
  · intro k l j hkl hj
    obtain ⟨hlt, hlj⟩ := (slot l j).mp hj
    obtain ⟨i, hi⟩ := hh.2.2.1 k l j hkl hlj
    exact ⟨i, (slot k i).mpr ⟨(hh.2.1 k l i j hkl hi hlj).trans hlt, hi⟩⟩
  · intro k hk
    by_cases ht : (h.val k).1 < t
    · simpa only [actionPast, ht, ite_true] using
        hh.2.2.2 k (by simpa only [actionPast, ht, ite_true] using hk)
    · simp [actionPast, ht]

/-- Drop any cut-time act from the future side. On a chronological
nonnegative record there is at most one; the closed prefix already owns it.
This also gives a total world program on arbitrary prescribed future records. -/
def positiveHistory {C : Type*} (h : FiniteActionHistory C) : FiniteActionHistory C :=
  dropHistory h (if (h.val 0).1 ≤ 0 then 1 else 0)

/-- Dropping slots commutes with strict-past restriction. -/
theorem dropHistory_past {C : Type*} (h : FiniteActionHistory C) (d : ℕ) (t : ℝ) :
    dropHistory (actionPast t h) d = actionPast t (dropHistory h d) := rfl

/-- The positive future is chronological and every occupied time is
strictly positive, including on arbitrary prescribed chronological records. -/
theorem positiveHistory_valid {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) :
    ChronologicalHistory (positiveHistory h) ∧
      ∀ k i, ((positiveHistory h).val k).2 = .inl i →
        0 < ((positiveHistory h).val k).1 := by
  have hd (d : ℕ) : ChronologicalHistory (dropHistory h d) := by
    refine ⟨fun k i hi ↦ hh.1 _ i hi, ?_, ?_, fun k hi ↦ hh.2.2.2 _ hi⟩
    · intro k l i j hkl hi hj
      exact hh.2.1 _ _ i j (by omega) hi hj
    · intro k l j hkl hj
      exact hh.2.2.1 _ _ j (by omega) hj
  refine ⟨hd _, ?_⟩
  intro k i hi
  by_cases hz : (h.val 0).1 ≤ 0
  · simp only [positiveHistory, hz, ite_true, dropHistory] at hi ⊢
    obtain ⟨j, hj⟩ := hh.2.2.1 0 (1 + k) i (by omega) hi
    exact (hh.1 0 j hj).trans_lt (hh.2.1 0 (1+k) j i (by omega) hj hi)
  · have hp : 0 < (h.val 0).1 := lt_of_not_ge hz
    simp only [positiveHistory, hz, ite_false, dropHistory, zero_add] at hi ⊢
    exact hp.trans_le (chronological_first_le hh hi)

/-- Positive-tail extraction is causal. In particular erasing unseen
future acts cannot alter the elapsed world's input. -/
theorem positiveHistory_past {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (t : ℝ) :
    positiveHistory (actionPast t h) = actionPast t (positiveHistory h) := by
  by_cases ht : (h.val 0).1 < t
  · have he : ((actionPast t h).val 0).1 = (h.val 0).1 := by simp [actionPast, ht]
    simp only [positiveHistory, he, dropHistory_past]
  · have he := actionPast_empty_of_first hh t (le_of_not_gt ht)
    unfold positiveHistory
    rw [← dropHistory_past, he]
    apply Subtype.ext
    funext k
    rfl

/-- Translation and joining commute with a strict future cut, after
restricting the joined record at the corresponding original time. -/
theorem joinHistory_past {C : Type*} (c t : ℝ) (past future : FiniteActionHistory C) :
    actionPast (c + t) (joinHistory c past (actionPast t future)) =
      actionPast (c + t) (joinHistory c past future) := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex past
  · simp [actionPast, joinHistory, hk]
  · simp only [actionPast, joinHistory, hk, ite_false]
    cases he : (future.val (k - nextIndex past)).2 with
    | inr u =>
      by_cases ht : (future.val (k - nextIndex past)).1 < t <;>
        simp [ht, shiftActionSlot, he, emptyActionSlot]
    | inl i =>
      by_cases ht : (future.val (k - nextIndex past)).1 < t
      · simp [ht, shiftActionSlot, he]
      · have hn : ¬c + (future.val (k - nextIndex past)).1 < c + t := by linarith
        simp [ht, shiftActionSlot, he, hn, emptyActionSlot]

/-- A cut at `c` as an actual run makes it: a chronological past whose
every act is at or before the cut, and a chronological future whose
every act is strictly after it, in the future's own elapsed time. -/
def CutValid {C : Type*} (c : ℝ) (past future : FiniteActionHistory C) : Prop :=
  ChronologicalHistory past ∧
  (∀ k i, (past.val k).2 = .inl i → (past.val k).1 ≤ c) ∧
  ChronologicalHistory future ∧
  (∀ k i, (future.val k).2 = .inl i → 0 < (future.val k).1)

/-- Restricting the future to its strict past preserves all four cut
conditions. In particular it creates no act at the elapsed origin. -/
theorem CutValid.actionPast {C : Type*} {c : ℝ} {past future : FiniteActionHistory C}
    (h : CutValid c past future) (t : ℝ) : CutValid c past (actionPast t future) := by
  refine ⟨h.1, h.2.1, actionPast_chronological h.2.2.1 t, ?_⟩
  intro k i hi
  by_cases ht : (future.val k).1 < t
  · simp only [MindFormal.actionPast, ht, ite_true] at hi ⊢
    exact h.2.2.2 k i hi
  · simp [MindFormal.actionPast, ht, emptyActionSlot] at hi

/-- A closed chronological prefix joined to a strictly positive future
record is chronological, even when an old event lies exactly at the cut. -/
theorem joinHistory_valid {C : Type*} (c : ℝ) (hc : 0 ≤ c)
    (past future : FiniteActionHistory C) (hp : ChronologicalHistory past)
    (hf : ChronologicalHistory future)
    (hpc : ∀ k i, (past.val k).2 = .inl i → (past.val k).1 ≤ c)
    (hft : ∀ k i, (future.val k).2 = .inl i → 0 < (future.val k).1) :
    ChronologicalHistory (joinHistory c past future) := by
  have slot (k : ℕ) (i : C) : ((joinHistory c past future).val k).2 = .inl i ↔
      if k < nextIndex past then (past.val k).2 = .inl i
      else (future.val (k - nextIndex past)).2 = .inl i := by
    simp only [joinHistory]
    split_ifs <;> simp_all [shiftActionSlot]
    split <;> simp_all [emptyActionSlot]
  have time (k : ℕ) (i : C) (hi : ((joinHistory c past future).val k).2 = .inl i) :
      ((joinHistory c past future).val k).1 =
        if k < nextIndex past then (past.val k).1
        else c + (future.val (k - nextIndex past)).1 := by
    rw [slot] at hi
    by_cases hk : k < nextIndex past
    · simp [joinHistory, hk]
    · simp only [hk, ite_false] at hi
      simp [joinHistory, hk, shiftActionSlot, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i hi
    rw [time k i hi]
    rw [slot] at hi
    split_ifs at hi ⊢ with hk
    · exact hp.1 k i hi
    · exact add_nonneg hc (hf.1 _ i hi)
  · intro k l i j hkl hi hj
    rw [time k i hi, time l j hj]
    rw [slot] at hi hj
    split_ifs at hi hj ⊢ with hk hl
    · exact hp.2.1 k l i j hkl hi hj
    · exact (hpc k i hi).trans_lt (by linarith [hft _ j hj])
    · omega
    · linarith [hf.2.1 (k - nextIndex past) (l - nextIndex past) i j (by omega) hi hj]
  · intro k l j hkl hj
    rw [slot] at hj
    by_cases hk : k < nextIndex past
    · have he := nextIndex_minimal past hk
      cases hi : (past.val k).2 with
      | inl i => exact ⟨i, (slot k i).mpr (by simp [hk, hi])⟩
      | inr u => cases u; exact False.elim (he hi)
    · have hl : ¬l < nextIndex past := by omega
      simp only [hl, ite_false] at hj
      obtain ⟨i, hi⟩ := hf.2.2.1 (k - nextIndex past) (l - nextIndex past) j (by omega) hj
      exact ⟨i, (slot k i).mpr (by simp [hk, hi])⟩
  · intro k hi
    by_cases hk : k < nextIndex past
    · have he := nextIndex_minimal past hk
      exact False.elim (he (by simpa [joinHistory, hk] using hi))
    · simp only [joinHistory, hk, ite_false] at hi ⊢
      cases he : (future.val (k - nextIndex past)).2 with
      | inl i => simp [shiftActionSlot, he] at hi
      | inr u => simp [shiftActionSlot, he]

/-- A record already strictly after the cut is unchanged by the total
positive-tail adapter. -/
theorem positiveHistory_eq {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h)
    (ht : ∀ k i, (h.val k).2 = .inl i → 0 < (h.val k).1) :
    positiveHistory h = h := by
  by_cases hz : (h.val 0).1 ≤ 0
  · have he : (h.val 0).2 = .inr () := by
      cases hi : (h.val 0).2 with
      | inl i => exact False.elim (not_lt_of_ge hz (ht 0 i hi))
      | inr u => cases u; rfl
    have hn : nextIndex h = 0 := (Nat.find_eq_zero _).mpr he
    apply Subtype.ext
    funext k
    simp only [positiveHistory, hz, ite_true, dropHistory]
    rw [chronological_after_next hh (by omega), chronological_after_next hh (by omega)]
  · apply Subtype.ext
    funext k
    simp [positiveHistory, hz, dropHistory]

namespace RetainedClock
variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- Every occupied closed-prefix slot is at or before its cut. -/
theorem native_closed_time (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H)
    (k : ℕ) (i : Fin N)
    (hi : ((nativeActionHistory (S.closedPrefix c hc)).val k).2 = .inl i) :
    ((nativeActionHistory (S.closedPrefix c hc)).val k).1 ≤ c := by
  change (match ((S.closedPrefix c hc).search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).2 = .inl i at hi
  change (match ((S.closedPrefix c hc).search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).1 ≤ c
  cases he : ((S.closedPrefix c hc).search k).event with
  | none => simp [he, emptyActionSlot] at hi
  | some p => exact ((closed_event S c hc k p.1 p.2).mp he).2

/-- Every constructed future event is strictly after the closed cut. -/
theorem future_event_positive (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ)
    (k : ℕ) (t : ℝ) (i : Fin N) (he : (F.search k).event = some (t, i)) : 0 < t := by
  rw [future_events S c hc0 hc hg F k] at he
  obtain ⟨⟨u, j⟩, hu, hp⟩ := Option.map_eq_some_iff.mp he
  have htime : u - c = t := congrArg Prod.fst hp
  have ht := future_strict S c hc k hu
  linarith

/-- Closed prefix plus reindexed future equals the original record
slot by slot, including absent slots and an event exactly at the cut. -/
theorem native_joinHistory (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    joinHistory c (nativeActionHistory (S.closedPrefix c hc)) (nativeActionHistory F) =
      nativeActionHistory S := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex (nativeActionHistory (S.closedPrefix c hc))
  · have hm := nextIndex_minimal (nativeActionHistory (S.closedPrefix c hc)) hk
    cases he : ((S.closedPrefix c hc).search k).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hm
    | some p =>
      have hs := ((closed_event S c hc k p.1 p.2).mp he).1
      simp only [joinHistory, hk, ite_true]
      change (match ((S.closedPrefix c hc).search k).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) =
        (match (S.search k).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2))
      rw [he, hs]
  · have he := future_events S c hc0 hc hg F
      (k - nextIndex (nativeActionHistory (S.closedPrefix c hc)))
    rw [Nat.add_sub_of_le (le_of_not_gt hk)] at he
    simp only [joinHistory, hk, ite_false]
    change shiftActionSlot c
      (match (F.search (k - nextIndex (nativeActionHistory (S.closedPrefix c hc)))).event with
      | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) =
      (match (S.search k).event with
      | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2))
    cases hs : (S.search k).event with
    | none =>
      simp only [hs, Option.map_none] at he
      rw [he]
      rfl
    | some p =>
      simp only [hs, Option.map_some] at he
      rw [he]
      simp [shiftActionSlot]

/-- The elapsed-world positive-tail adapter does not discard any actual
future native event. -/
theorem native_positive_future (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    positiveHistory (nativeActionHistory F) = nativeActionHistory F := by
  apply positiveHistory_eq (nativeActionHistory_chronological F)
  intro k i hi
  cases he : (F.search k).event with
  | none => simp [nativeActionHistory, he, emptyActionSlot] at hi
  | some p =>
    simpa [nativeActionHistory, he] using future_event_positive S c hc0 hc hg F k p.1 p.2 he

/-- The closed prefix and the constructed future of a native schedule
satisfy exactly the four conditions used by homogeneous composition. -/
theorem native_cutValid (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    CutValid c (nativeActionHistory (S.closedPrefix c hc)) (nativeActionHistory F) := by
  refine ⟨nativeActionHistory_chronological _, native_closed_time S c hc,
    nativeActionHistory_chronological F, ?_⟩
  have hv := positiveHistory_valid (nativeActionHistory_chronological F)
  rw [native_positive_future S c hc0 hc hg F] at hv
  exact hv.2

end RetainedClock
end
end MindFormal
