import MindFormal.Run.HistorySplice
import MindFormal.Run.ActMemorySplice
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set RetainedClock
attribute [local instance] Classical.propDecidable

/-- The closed part of a finite record retains an act exactly at the cut.
It is defined on all records and introduces no new occupied slots. -/
def closedHistory {C : Type*} (c : ℝ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ if (h.val k).1 ≤ c then h.val k else emptyActionSlot C, by
    obtain ⟨n, hn⟩ := h.property
    refine ⟨n, fun k hk ↦ ?_⟩
    simp only [hn k hk]
    split <;> rfl⟩

/-- Occupancy in the closed prefix is exactly occupancy in the original
record together with its time being no later than the cut. -/
theorem closedHistory_slot {C : Type*} (c : ℝ) (h : FiniteActionHistory C) (k : ℕ) (i : C) :
    ((closedHistory c h).val k).2 = .inl i ↔
      (h.val k).1 ≤ c ∧ (h.val k).2 = .inl i := by
  by_cases ht : (h.val k).1 ≤ c <;> simp [closedHistory, ht, emptyActionSlot]

/-- Every retained occupied slot has exactly its original time and
label; this includes acts at the cut rather than dropping them. -/
theorem closedHistory_occupied {C : Type*} (c : ℝ) (h : FiniteActionHistory C)
    {k : ℕ} {i : C} (hi : ((closedHistory c h).val k).2 = .inl i) :
    (closedHistory c h).val k = h.val k := by
  simp [closedHistory, ((closedHistory_slot c h k i).mp hi).1]

/-- A closed restriction preserves chronological order and the occupied
prefix, for every cut and every chronological finite record. -/
theorem closedHistory_chronological {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) : ChronologicalHistory (closedHistory c h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i hi
    rw [closedHistory_occupied c h hi]
    exact hh.1 k i ((closedHistory_slot c h k i).mp hi).2
  · intro k l i j hkl hi hj
    rw [closedHistory_occupied c h hi, closedHistory_occupied c h hj]
    exact hh.2.1 k l i j hkl ((closedHistory_slot c h k i).mp hi).2
      ((closedHistory_slot c h l j).mp hj).2
  · intro k l j hkl hj
    obtain ⟨hlt, hlj⟩ := (closedHistory_slot c h l j).mp hj
    obtain ⟨i, hi⟩ := hh.2.2.1 k l j hkl hlj
    exact ⟨i, (closedHistory_slot c h k i).mpr
      ⟨(hh.2.1 k l i j hkl hi hlj).le.trans hlt, hi⟩⟩
  · intro k hk
    by_cases ht : (h.val k).1 ≤ c
    · simpa only [closedHistory, ht, ite_true] using
        hh.2.2.2 k (by simpa only [closedHistory, ht, ite_true] using hk)
    · simp [closedHistory, ht]

/-- An original occupied slot beyond the closed prefix lies strictly
after the cut. No assumption that the record was generated natively is needed. -/
theorem after_closedHistory {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) {k : ℕ}
    (hk : nextIndex (closedHistory c h) ≤ k) {i : C} (hi : (h.val k).2 = .inl i) :
    c < (h.val k).1 := by
  by_contra ht
  have hs := (closedHistory_slot c h k i).mpr ⟨le_of_not_gt ht, hi⟩
  rw [chronological_after_next (closedHistory_chronological hh c) hk] at hs
  contradiction

/-- The remaining record starts at the first slot outside the closed
prefix and rebases each occupied time by the cut. Empty slots stay canonical. -/
def laterHistory {C : Type*} (c : ℝ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ shiftActionSlot (-c) (h.val (nextIndex (closedHistory c h) + k)), by
    obtain ⟨n, hn⟩ := h.property
    exact ⟨n, fun k hk ↦ by
      dsimp only
      rw [hn _ (by omega)]
      rfl⟩⟩

/-- Rebasing the remaining record preserves exactly its original
occupied labels; no timestamp can create or delete an act. -/
theorem laterHistory_slot {C : Type*} (c : ℝ) (h : FiniteActionHistory C) (k : ℕ) (i : C) :
    ((laterHistory c h).val k).2 = .inl i ↔
      (h.val (nextIndex (closedHistory c h) + k)).2 = .inl i := by
  cases he : (h.val (nextIndex (closedHistory c h) + k)).2 <;>
    simp [laterHistory, shiftActionSlot, he, emptyActionSlot]

/-- The elapsed time of a remaining act is its original time minus
the cut, including the case of a cut in an unfinished market phase. -/
theorem laterHistory_time {C : Type*} (c : ℝ) (h : FiniteActionHistory C)
    {k : ℕ} {i : C} (hi : ((laterHistory c h).val k).2 = .inl i) :
    ((laterHistory c h).val k).1 = -c + (h.val (nextIndex (closedHistory c h) + k)).1 := by
  simp [laterHistory, shiftActionSlot, (laterHistory_slot c h k i).mp hi]

/-- Splitting any chronological finite record produces exactly the
cut-valid records accepted by homogeneous composition. The cut owns its act. -/
theorem closed_later_cutValid {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) : CutValid c (closedHistory c h) (laterHistory c h) := by
  have pos (k : ℕ) (i : C) (hi : ((laterHistory c h).val k).2 = .inl i) :
      0 < ((laterHistory c h).val k).1 := by
    rw [laterHistory_time c h hi]
    have ht := after_closedHistory hh c (Nat.le_add_right _ _) ((laterHistory_slot c h k i).mp hi)
    linarith
  refine ⟨closedHistory_chronological hh c, ?_, ⟨?_, ?_, ?_, ?_⟩, pos⟩
  · intro k i hi
    rw [closedHistory_occupied c h hi]
    exact ((closedHistory_slot c h k i).mp hi).1
  · exact fun k i hi ↦ (pos k i hi).le
  · intro k l i j hkl hi hj
    rw [laterHistory_time c h hi, laterHistory_time c h hj]
    have ht := hh.2.1 _ _ i j (show nextIndex (closedHistory c h) + k <
      nextIndex (closedHistory c h) + l by omega)
      ((laterHistory_slot c h k i).mp hi) ((laterHistory_slot c h l j).mp hj)
    linarith
  · intro k l j hkl hj
    obtain ⟨i, hi⟩ := hh.2.2.1 _ _ j (show nextIndex (closedHistory c h) + k <
      nextIndex (closedHistory c h) + l by omega) ((laterHistory_slot c h l j).mp hj)
    exact ⟨i, (laterHistory_slot c h k i).mpr hi⟩
  · intro k hi
    cases he : (h.val (nextIndex (closedHistory c h) + k)).2 with
    | inl i => simp [laterHistory, shiftActionSlot, he] at hi
    | inr u => simp [laterHistory, shiftActionSlot, he]

/-- The closed prefix and rebased later rest reconstruct the original
chronological record slot for slot, including absent slots and cut-time acts. -/
theorem joinHistory_closed_later {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) :
    joinHistory c (closedHistory c h) (laterHistory c h) = h := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex (closedHistory c h)
  · have hn := nextIndex_minimal (closedHistory c h) hk
    obtain ⟨i, hi⟩ : ∃ i, ((closedHistory c h).val k).2 = .inl i := by
      cases he : ((closedHistory c h).val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (hn he)
    simpa only [joinHistory, hk, ite_true] using closedHistory_occupied c h hi
  · simp only [joinHistory, hk, ite_false, laterHistory,
      Nat.add_sub_of_le (le_of_not_gt hk)]
    cases he : (h.val k).2 with
    | inl i =>
      simp only [shiftActionSlot, he, add_neg_cancel_left]
      exact Prod.ext rfl he.symm
    | inr u =>
      have hc := hh.2.2.2 k (by cases u; exact he)
      simp [shiftActionSlot, hc, emptyActionSlot]

/-- Closing an already closed chronological record changes no slot. -/
theorem closedHistory_eq_of_before {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ)
    (ht : ∀ k i, (h.val k).2 = .inl i → (h.val k).1 ≤ c) :
    closedHistory c h = h := by
  apply Subtype.ext
  funext k
  cases he : (h.val k).2 with
  | inl i => simp [closedHistory, ht k i he]
  | inr u =>
    have hc := hh.2.2.2 k (by cases u; exact he)
    simp only [closedHistory, hc]
    split <;> rfl

/-- A chronological record's two parts partition its occupied count. -/
theorem nextIndex_closed_add_later {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) :
    nextIndex (closedHistory c h) + nextIndex (laterHistory c h) = nextIndex h := by
  rw [← nextIndex_joinHistory, joinHistory_closed_later hh]

/-- Consuming a closed prefix cannot increase the number of remaining acts. -/
theorem nextIndex_later_le {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) : nextIndex (laterHistory c h) ≤ nextIndex h := by
  have := nextIndex_closed_add_later hh c
  omega

/-- A closed prefix containing an act removes at least one occupied slot. -/
theorem nextIndex_later_lt {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) (c : ℝ) {i : C}
    (hi : ((closedHistory c h).val 0).2 = .inl i) :
    nextIndex (laterHistory c h) < nextIndex h := by
  have hz : nextIndex (closedHistory c h) ≠ 0 := by
    intro hz
    have he := nextIndex_empty (closedHistory c h)
    rw [hz, hi] at he
    contradiction
  have := nextIndex_closed_add_later hh c
  omega

/-- Closing after a valid join closes only its future part. -/
theorem closedHistory_join_after {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (s : ℝ) (hs : 0 ≤ s) :
    closedHistory (c + s) (joinHistory c p f) = joinHistory c p (closedHistory s f) := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex p
  · have he := nextIndex_minimal p hk
    obtain ⟨i, hi⟩ : ∃ i, (p.val k).2 = .inl i := by
      cases hi : (p.val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (he hi)
    have ht : (p.val k).1 ≤ c + s := (hv.2.1 k i hi).trans (by linarith)
    simp [closedHistory, joinHistory, hk, ht]
  · simp only [closedHistory, joinHistory, hk, ite_false]
    cases he : (f.val (k - nextIndex p)).2 with
    | inl i =>
      by_cases ht : (f.val (k - nextIndex p)).1 ≤ s
      · have ht' : c + (f.val (k - nextIndex p)).1 ≤ c + s := by linarith
        simp [shiftActionSlot, he, ht, ht']
      · have ht' : ¬c + (f.val (k - nextIndex p)).1 ≤ c + s := by linarith
        simp [shiftActionSlot, he, ht, ht', emptyActionSlot]
    | inr u =>
      have hc := hv.2.2.1.2.2.2 (k - nextIndex p) (by cases u; exact he)
      simp only [hc, shiftActionSlot, emptyActionSlot]
      split_ifs <;> rfl

/-- Closing before a valid join sees only the past part. -/
theorem closedHistory_join_before {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (e : ℝ) (he : e ≤ c) :
    closedHistory e (joinHistory c p f) = closedHistory e p := by
  apply Subtype.ext
  funext k
  by_cases hk : k < nextIndex p
  · simp [closedHistory, joinHistory, hk]
  · have hp := chronological_after_next hv.1 (le_of_not_gt hk)
    simp only [closedHistory, joinHistory, hk, ite_false, hp]
    cases hf : (f.val (k - nextIndex p)).2 with
    | inl i =>
      have ht : ¬c + (f.val (k - nextIndex p)).1 ≤ e := by
        have := hv.2.2.2 _ i hf
        linarith
      simp only [shiftActionSlot, hf, ht, ite_false]
      split <;> rfl
    | inr u =>
      simp only [shiftActionSlot, hf]

/-- Closing the future of a valid cut preserves each cut condition. -/
theorem CutValid.closedHistory {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (s : ℝ) :
    CutValid c p (closedHistory s f) := by
  refine ⟨hv.1, hv.2.1, closedHistory_chronological hv.2.2.1 s, ?_⟩
  intro k i hi
  rw [closedHistory_occupied s f hi]
  exact hv.2.2.2 k i ((closedHistory_slot s f k i).mp hi).2

/-- Successive translations add, including canonical empty slots. -/
theorem shiftActionSlot_add {C : Type*} (c s : ℝ) (p : ActionSlot C) :
    shiftActionSlot c (shiftActionSlot s p) = shiftActionSlot (c + s) p := by
  cases he : p.2 <;> simp [shiftActionSlot, he, emptyActionSlot, add_assoc]

/-- The rest after a cut following a valid join is the corresponding
rest of the future, with elapsed times measured from that later cut. -/
theorem laterHistory_join_after {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (s : ℝ) (hs : 0 ≤ s) :
    laterHistory (c + s) (joinHistory c p f) = laterHistory s f := by
  apply Subtype.ext
  funext k
  simp only [laterHistory, closedHistory_join_after hv s hs, nextIndex_joinHistory]
  simp only [joinHistory, show ¬nextIndex p + nextIndex (closedHistory s f) + k <
      nextIndex p by omega, ite_false,
    show nextIndex p + nextIndex (closedHistory s f) + k - nextIndex p =
      nextIndex (closedHistory s f) + k by omega,
    shiftActionSlot_add]
  congr 1
  ring

/-- Splitting a past before its old cut leaves a valid later past at
the residual cut. The original future remains strictly positive. -/
theorem CutValid.laterHistory {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (e : ℝ) :
    CutValid (c - e) (laterHistory e p) f := by
  refine ⟨(closed_later_cutValid hv.1 e).2.2.1, ?_, hv.2.2⟩
  intro k i hi
  rw [laterHistory_time e p hi]
  have := hv.2.1 _ i ((laterHistory_slot e p k i).mp hi)
  linarith

/-- The rest after a cut before a valid join is the remaining past
joined to the same future at the residual cut. -/
theorem laterHistory_join_before {C : Type*} {c : ℝ}
    {p f : FiniteActionHistory C} (hv : CutValid c p f) (e : ℝ) (he : e ≤ c) :
    laterHistory e (joinHistory c p f) =
      joinHistory (c - e) (laterHistory e p) f := by
  have hn := nextIndex_closed_add_later hv.1 e
  apply Subtype.ext
  funext k
  change shiftActionSlot (-e) ((joinHistory c p f).val
      (nextIndex (closedHistory e (joinHistory c p f)) + k)) =
    (if k < nextIndex (laterHistory e p) then
      shiftActionSlot (-e) (p.val (nextIndex (closedHistory e p) + k))
    else shiftActionSlot (c - e) (f.val (k - nextIndex (laterHistory e p))))
  rw [closedHistory_join_before hv e he]
  by_cases hk : k < nextIndex (laterHistory e p)
  · have hk' : nextIndex (closedHistory e p) + k < nextIndex p := by omega
    simp only [joinHistory, hk, hk', ite_true]
  · have hk' : ¬nextIndex (closedHistory e p) + k < nextIndex p := by omega
    have hind : nextIndex (closedHistory e p) + k - nextIndex p =
        k - nextIndex (laterHistory e p) := by omega
    simp only [joinHistory, hk, hk',
      ite_false, hind, shiftActionSlot_add]
    congr 1
    ring

end
end MindFormal
