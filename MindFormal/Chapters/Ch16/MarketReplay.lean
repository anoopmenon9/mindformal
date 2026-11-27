import MindFormal.Run.HistoryCut
import MindFormal.Run.ActMemorySegment
import MindFormal.Run.BilateralLedger
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {A : Type*} {N : A → ℕ} {Price : Type*}

/-- 18.11: a phase plan is an offered pair and price, or an idle length.
The distinct-pair and positive-length conditions are stated in `PlanValid`. -/
abbrev Plan (A Price : Type*) := Bilateral.Offer A Price ⊕ ℝ≥0

/-- 18.11: the stored first act includes its phase-relative time and label.
Absent acts stay absent; only the two parties' slots are retained in a phase. -/
abbrev Firsts (A : Type*) (N : A → ℕ) := (a : A) → Option (ℝ≥0 × Fin (N a))

/-- 18.11: the phase's ordinary coordinates, before imposing the invariant
that its deadline is still pending and the two first acts are not both present. -/
abbrev Phase (A : Type*) (N : A → ℕ) (Price : Type*) := Plan A Price × ℝ≥0 × Firsts A N

/-- 18.11: the memory coordinates are exactly the stream memory, ledger
and outstanding/idle phase. There is no retained replay record or source path. -/
abbrev Memory (M A : Type*) (N : A → ℕ) (Price : Type*) :=
  M × Bilateral.Ledger A × Phase A N Price

/-- 18.11: the primitive phase length is the common offer deadline or
the selected idle duration. An idle plan is not an offered encounter. -/
def length (deadline : ℝ≥0) : Plan A Price → ℝ≥0
  | .inl _ => deadline
  | .inr idle => idle

/-- 18.11: primitive plans have distinct parties, or an idle interval
between the declared minimum and deadline, as required by the completion menu.
This is data validation, not a restart or a market composition premise. -/
def PlanValid (deadline minimum : ℝ≥0) : Plan A Price → Prop
  | .inl offer => offer.1 ≠ offer.2.1
  | .inr idle => minimum ≤ idle ∧ idle ≤ deadline

/-- 18.11: ordinary phase memories have a pending deadline, phase-relative
first acts at or before their age, and no already-completed pair. -/
def PhaseValid (deadline minimum : ℝ≥0) (p : Phase A N Price) : Prop :=
  PlanValid deadline minimum p.1 ∧ p.2.1 < length deadline p.1 ∧
    match p.1 with
    | .inl offer =>
        (p.2.2 offer.1 = none ∨ p.2.2 offer.2.1 = none) ∧
        (∀ a q, p.2.2 a = some q → q.1 ≤ p.2.1) ∧
        (∀ a, a ≠ offer.1 → a ≠ offer.2.1 → p.2.2 a = none)
    | .inr _ => ∀ a, p.2.2 a = none

/-- 18.11: a new offer or idle phase begins at age zero and with no
remembered acts, after the settlement and the primitive step-end jump. -/
def fresh (plan : Plan A Price) : Phase A N Price := (plan, 0, fun _ ↦ none)

/-- Decode the first occupied record slot as a timed label, leaving
an absent slot absent. Valid chronological records have nonnegative times. -/
def firstSlot {C : Type*} (h : FiniteActionHistory C) : Option (ℝ≥0 × C) :=
  match (h.val 0).2 with
  | .inl i => some ((h.val 0).1.toNNReal, i)
  | .inr _ => none

/-- At a valid join the first slot is the past's first slot, if present,
otherwise the future's first slot translated by the cut. -/
theorem firstSlot_join {C : Type*} (c : ℝ≥0) {p f : FiniteActionHistory C}
    (hv : CutValid c p f) : firstSlot (joinHistory c p f) =
      (firstSlot p).or ((firstSlot f).map (fun q ↦ (c + q.1, q.2))) := by
  cases hp : (p.val 0).2 with
  | inl i =>
    have hn : 0 < nextIndex p := by
      by_contra hn
      have hz : nextIndex p = 0 := by omega
      have := nextIndex_empty p
      rw [hz, hp] at this
      contradiction
    simp [firstSlot, joinHistory, hn, hp]
  | inr u =>
    have hn : nextIndex p = 0 := (Nat.find_eq_zero _).mpr (by cases u; exact hp)
    cases hf : (f.val 0).2 with
    | inr v => simp [firstSlot, joinHistory, hn, hp, hf, shiftActionSlot, emptyActionSlot]
    | inl i =>
      have ht := hv.2.2.1.1 0 i hf
      have hadd : ((c : ℝ) + (f.val 0).1).toNNReal = c + (f.val 0).1.toNNReal := by
        calc _ = (c : ℝ).toNNReal + (f.val 0).1.toNNReal := Real.toNNReal_add c.2 ht
             _ = _ := congrArg (fun x : ℝ≥0 ↦ x + (f.val 0).1.toNNReal)
               (Real.toNNReal_coe (r := c))
      simp [firstSlot, joinHistory, hn, hp, hf, shiftActionSlot, hadd]

/-- A present first slot in a valid past is no later than the cut. -/
theorem firstSlot_past_le {C : Type*} (c : ℝ≥0) {p f : FiniteActionHistory C}
    (hv : CutValid c p f) {q : ℝ≥0 × C} (hq : firstSlot p = some q) : q.1 ≤ c := by
  unfold firstSlot at hq
  split at hq
  · rename_i i hi
    cases hq
    exact Real.toNNReal_le_iff_le_coe.mpr (hv.2.1 0 i hi)
  · contradiction

/-- A present first slot on the future side of a valid cut is positive. -/
theorem firstSlot_future_pos {C : Type*} (c : ℝ≥0) {p f : FiniteActionHistory C}
    (hv : CutValid c p f) {q : ℝ≥0 × C} (hq : firstSlot f = some q) : 0 < q.1 := by
  unfold firstSlot at hq
  split at hq
  · rename_i i hi
    cases hq
    exact Real.toNNReal_pos.mpr (hv.2.2.2 0 i hi)
  · contradiction

/-- A previously collected first act stays fixed. Otherwise the first
new act is translated from elapsed time into the phase's own age coordinate. -/
def collect (age : ℝ≥0) {C : Type*} (old : Option (ℝ≥0 × C))
    (h : FiniteActionHistory C) : Option (ℝ≥0 × C) :=
  old.or ((firstSlot h).map (fun q ↦ (age + q.1, q.2)))

/-- 18.11: record the parties' first acts and advance phase age, without
settling. Callers use the record closed at the elapsed time in this read. -/
def observe (p : Phase A N Price) (t : ℝ≥0)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : Phase A N Price :=
  (p.1, p.2.1 + t, fun a ↦ match p.1 with
    | .inl offer => if a = offer.1 ∨ a = offer.2.1 then collect p.2.1 (p.2.2 a) (history a)
        else none
    | .inr _ => none)

/-- Collecting across a valid cut preserves the original first act and
its phase-relative time, including an act exactly at the cut. -/
theorem collect_join {C : Type*} (age c : ℝ≥0) (old : Option (ℝ≥0 × C))
    {p f : FiniteActionHistory C} (hv : CutValid c p f) :
    collect (age + c) (collect age old p) f = collect age old (joinHistory c p f) := by
  simp only [collect, firstSlot_join c hv]
  cases old <;> cases firstSlot p <;> cases firstSlot f <;> simp [add_assoc]

/-- Observation of phase coordinates composes across the same cut-valid
records as the stream. No restart is assumed. -/
theorem observe_join (p : Phase A N Price) (c s : ℝ≥0)
    (X Y : (a : A) → FiniteActionHistory (Fin (N a)))
    (hv : ∀ a, CutValid c (X a) (Y a)) :
    observe (observe p c X) s Y =
      observe p (c + s) (fun a ↦ joinHistory c (X a) (Y a)) := by
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (add_assoc _ _ _) ?_
  funext a
  cases he : p.1 with
  | inr idle => simp [observe, he]
  | inl offer =>
    by_cases ha : a = offer.1 ∨ a = offer.2.1
    · simpa only [observe, he, ha, ite_true] using collect_join p.2.1 c (p.2.2 a) (hv a)
    · simp [observe, he, ha]

/-- A party already collected needs no elapsed time. A missing first act
uses its next record slot, capped at the remaining deadline; absence times out. -/
def partyEnd {C : Type*} (remaining : ℝ≥0) (old : Option (ℝ≥0 × C))
    (h : FiniteActionHistory C) : ℝ≥0 :=
  if old.isSome then 0 else
    match firstSlot h with
    | some q => min q.1 remaining
    | none => remaining

/-- A party already completing by the cut has the same capped end
on the joined record. Later acts cannot replace its first act. -/
theorem partyEnd_join_before {C : Type*} (r c : ℝ≥0) (old : Option (ℝ≥0 × C))
    {p f : FiniteActionHistory C} (hv : CutValid c p f)
    (hp : partyEnd r old p ≤ c) :
    partyEnd r old (joinHistory c p f) = partyEnd r old p := by
  cases old with
  | some q => simp [partyEnd]
  | none =>
    simp only [partyEnd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      firstSlot_join c hv]
    cases hs : firstSlot p with
    | some q => simp
    | none =>
      have hr : r ≤ c := by simpa [partyEnd, hs] using hp
      cases hf : firstSlot f with
      | none => simp
      | some q => simp [min_eq_right (hr.trans le_self_add)]

/-- Capping an arrival translated by a cut is the translation of its
residual cap, provided the deadline is after the cut. -/
theorem min_shift (r c q : ℝ≥0) (hc : c ≤ r) :
    min (c + q) r = c + min q (r - c) := by
  have hr : c + (r - c) = r := add_tsub_cancel_of_le hc
  calc min (c + q) r = min (c + q) (c + (r - c)) := by rw [hr]
       _ = c + min q (r - c) := min_add_add_left _ _ _

/-- A party's capped end after joining, clipped below at the cut,
is the cut plus its residual end from the observed phase. -/
theorem partyEnd_join_max {C : Type*} (r age c : ℝ≥0)
    (old : Option (ℝ≥0 × C)) {p f : FiniteActionHistory C}
    (hv : CutValid c p f) (hc : c < r) :
    max c (partyEnd r old (joinHistory c p f)) =
      c + partyEnd (r - c) (collect age old p) f := by
  cases old with
  | some q => simp [partyEnd, collect]
  | none =>
    cases hs : firstSlot p with
    | some q =>
      have hq := firstSlot_past_le c hv hs
      simp [partyEnd, collect, firstSlot_join c hv, hs,
        max_eq_left ((min_le_left q.1 r).trans hq)]
    | none =>
      cases hf : firstSlot f with
      | none => simp [partyEnd, collect, firstSlot_join c hv, hs, hf,
          max_eq_right hc.le, add_tsub_cancel_of_le hc.le]
      | some q =>
        simp [partyEnd, collect, firstSlot_join c hv, hs, hf,
          min_shift r c q.1 hc.le]

/-- A party unfinished at the cut is still unfinished at the cut on
the joined record: future acts are strictly after zero. -/
theorem partyEnd_join_gt {C : Type*} (r c : ℝ≥0) (old : Option (ℝ≥0 × C))
    {p f : FiniteActionHistory C} (hv : CutValid c p f)
    (hp : c < partyEnd r old p) : c < partyEnd r old (joinHistory c p f) := by
  cases old with
  | some q => simp [partyEnd] at hp
  | none =>
    cases hs : firstSlot p with
    | some q =>
      have hq := firstSlot_past_le c hv hs
      have hle : partyEnd r none p ≤ c := by
        simpa [partyEnd, hs] using (min_le_left q.1 r).trans hq
      exact False.elim ((not_lt_of_ge hle) hp)
    | none =>
      have hr : c < r := by simpa [partyEnd, hs] using hp
      cases hf : firstSlot f with
      | none => simpa [partyEnd, firstSlot_join c hv, hs, hf] using hr
      | some q =>
        have hq := firstSlot_future_pos c hv hf
        simpa [partyEnd, firstSlot_join c hv, hs, hf] using
          lt_min (lt_add_of_pos_right c hq) hr

/-- 18.11: the phase ends when both first acts have arrived or its
deadline expires. Idle ends at its remaining duration and has no parties. -/
def phaseEnd (deadline : ℝ≥0) (p : Phase A N Price)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : ℝ≥0 :=
  let remaining := length deadline p.1 - p.2.1
  match p.1 with
  | .inl offer => max (partyEnd remaining (p.2.2 offer.1) (history offer.1))
      (partyEnd remaining (p.2.2 offer.2.1) (history offer.2.1))
  | .inr _ => remaining

/-- A valid plan has positive length, from the two primitive positive
durations; this is not a positive pause between successive acts. -/
theorem length_pos {deadline minimum : ℝ≥0} (hd : 0 < deadline)
    (hm : 0 < minimum) {p : Plan A Price} (hp : PlanValid deadline minimum p) :
    0 < length deadline p := by
  cases p with
  | inl offer => exact hd
  | inr idle => exact hm.trans_le hp.1

/-- The primitive step-end rule starts a valid phase whenever it
returns a valid plan. No earlier first act is carried into the new offer. -/
theorem fresh_valid {deadline minimum : ℝ≥0} (hd : 0 < deadline)
    (hm : 0 < minimum) {p : Plan A Price} (hp : PlanValid deadline minimum p) :
    PhaseValid deadline minimum (fresh (N := N) p) := by
  refine ⟨hp, length_pos hd hm hp, ?_⟩
  cases p <;> simp [fresh]

/-- Every party's completion is capped by the remaining deadline. -/
theorem partyEnd_le {C : Type*} (r : ℝ≥0) (old : Option (ℝ≥0 × C))
    (h : FiniteActionHistory C) : partyEnd r old h ≤ r := by
  unfold partyEnd
  split
  · exact bot_le
  · cases firstSlot h with
    | none => exact le_rfl
    | some q => exact min_le_right _ _

/-- The phase's end never exceeds its remaining length. -/
theorem phaseEnd_le (deadline : ℝ≥0) (p : Phase A N Price)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    phaseEnd deadline p h ≤ length deadline p.1 - p.2.1 := by
  unfold phaseEnd
  cases p.1 with
  | inl offer => exact max_le (partyEnd_le _ _ _) (partyEnd_le _ _ _)
  | inr idle => exact le_rfl

/-- A phase ending by the cut ends at the identical time on the joined
record. This includes timeout and an act exactly at the cut. -/
theorem phaseEnd_join_before (deadline : ℝ≥0) (p : Phase A N Price) (c : ℝ≥0)
    (X Y : (a : A) → FiniteActionHistory (Fin (N a)))
    (hv : ∀ a, CutValid c (X a) (Y a)) (hc : phaseEnd deadline p X ≤ c) :
    phaseEnd deadline p (fun a ↦ joinHistory c (X a) (Y a)) = phaseEnd deadline p X := by
  cases he : p.1 with
  | inr idle => simp [phaseEnd, he]
  | inl offer =>
    simp only [phaseEnd, he] at hc ⊢
    rw [partyEnd_join_before _ c _ (hv offer.1) ((le_max_left _ _).trans hc),
      partyEnd_join_before _ c _ (hv offer.2.1) ((le_max_right _ _).trans hc)]

/-- If the cut precedes the phase end, the joined end is the cut plus
the end read from the observed phase and the future's own record. -/
theorem phaseEnd_join_after (deadline : ℝ≥0) (p : Phase A N Price) (c : ℝ≥0)
    (X Y : (a : A) → FiniteActionHistory (Fin (N a)))
    (hv : ∀ a, CutValid c (X a) (Y a)) (hc : c < phaseEnd deadline p X) :
    phaseEnd deadline p (fun a ↦ joinHistory c (X a) (Y a)) =
      c + phaseEnd deadline (observe p c X) Y := by
  have hr := hc.trans_le (phaseEnd_le deadline p X)
  cases he : p.1 with
  | inr idle =>
    simpa only [phaseEnd, observe, he, tsub_add_eq_tsub_tsub] using
      (add_tsub_cancel_of_le hr.le).symm
  | inl offer =>
    let r := length deadline p.1 - p.2.1
    have hc' : c < max (partyEnd r (p.2.2 offer.1) (X offer.1))
        (partyEnd r (p.2.2 offer.2.1) (X offer.2.1)) := by
      simpa only [r, phaseEnd, he] using hc
    have hjoin : c < max
        (partyEnd r (p.2.2 offer.1) (joinHistory c (X offer.1) (Y offer.1)))
        (partyEnd r (p.2.2 offer.2.1) (joinHistory c (X offer.2.1) (Y offer.2.1))) := by
      rcases lt_max_iff.mp hc' with hs | hb
      · exact (partyEnd_join_gt r c _ (hv _) hs).trans_le (le_max_left _ _)
      · exact (partyEnd_join_gt r c _ (hv _) hb).trans_le (le_max_right _ _)
    have hs := partyEnd_join_max r p.2.1 c (p.2.2 offer.1) (hv offer.1) hr
    have hb := partyEnd_join_max r p.2.1 c (p.2.2 offer.2.1) (hv offer.2.1) hr
    have hmax := congrArg₂ max hs hb
    rw [max_add_add_left] at hmax
    have hleft : ∀ x y : ℝ≥0, max (max c x) (max c y) = max c (max x y) := by
      intro x y
      exact max_max_max_comm c x c y |>.trans (by rw [max_self])
    rw [hleft, max_eq_right hjoin.le] at hmax
    simpa only [r, phaseEnd, observe, he, tsub_add_eq_tsub_tsub,
      true_or, or_true, ite_true] using hmax

/- The two empty-record facts use the invariant, not a positive pause
between all market events. -/

/-- With no new acts, an unfinished valid phase ends at its remaining
deadline. In particular its end is strictly positive. -/
theorem phaseEnd_empty {deadline minimum : ℝ≥0} {p : Phase A N Price}
    (hp : PhaseValid deadline minimum p) :
    phaseEnd deadline p (fun a ↦ emptyHistory (Fin (N a))) =
      length deadline p.1 - p.2.1 := by
  cases he : p.1 with
  | inr idle => simp [phaseEnd, he]
  | inl offer =>
    have hv := hp.2.2
    rw [he] at hv
    rcases hv.1 with hs | hb
    · cases ho : p.2.2 offer.2.1 <;>
        simp [phaseEnd, he, hs, ho, partyEnd, firstSlot, emptyHistory, emptyActionSlot]
    · cases ho : p.2.2 offer.1 <;>
        simp [phaseEnd, he, hb, ho, partyEnd, firstSlot, emptyHistory, emptyActionSlot]

/-- Observing no elapsed time and no acts preserves every valid phase
coordinate, including a stored first act and absent bystander slots. -/
theorem observe_zero_empty {deadline minimum : ℝ≥0} {p : Phase A N Price}
    (hp : PhaseValid deadline minimum p) :
    observe p 0 (fun a ↦ emptyHistory (Fin (N a))) = p := by
  refine Prod.ext (by rfl) (Prod.ext (add_zero _) ?_)
  funext a
  cases he : p.1 with
  | inr idle =>
    have hv := hp.2.2
    rw [he] at hv
    simpa only [observe, he] using (hv a).symm
  | inl offer =>
    have hv := hp.2.2
    rw [he] at hv
    by_cases ha : a = offer.1 ∨ a = offer.2.1
    · cases ho : p.2.2 a <;>
        simp [observe, he, ha, ho, collect, firstSlot, emptyHistory, emptyActionSlot]
    · simp only [observe, he, ha, ite_false]
      exact (hv.2.2 a (fun h ↦ ha (Or.inl h)) (fun h ↦ ha (Or.inr h))).symm

/-- A decoded first act in a closed record is no later than its cut,
including arbitrary nonchronological input codes. -/
theorem firstSlot_closed_le {C : Type*} (t : ℝ≥0) (h : FiniteActionHistory C)
    {q : ℝ≥0 × C} (hq : firstSlot (closedHistory t h) = some q) : q.1 ≤ t := by
  unfold firstSlot at hq
  split at hq
  · rename_i i hi
    have ht := ((closedHistory_slot t h 0 i).mp hi).1
    have he := closedHistory_occupied t h hi
    cases hq
    rw [he]
    exact Real.toNNReal_le_iff_le_coe.mpr ht
  · contradiction

/-- A retained first act stays within the advanced phase age. -/
theorem collect_time {C : Type*} (age t : ℝ≥0) (old : Option (ℝ≥0 × C))
    (h : FiniteActionHistory C) (ho : ∀ q, old = some q → q.1 ≤ age)
    {q : ℝ≥0 × C} (hq : collect age old (closedHistory t h) = some q) :
    q.1 ≤ age + t := by
  cases old with
  | some r =>
    simp only [collect] at hq
    cases hq
    exact (ho q rfl).trans le_self_add
  | none =>
    simp only [collect] at hq
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact add_le_add le_rfl (firstSlot_closed_le t h hr)

/-- If a previously missing first act has been collected by the cut,
that party's capped end on the original record is at or before the cut. -/
theorem partyEnd_le_of_collected {C : Type*} (r age t : ℝ≥0)
    (old : Option (ℝ≥0 × C)) (h : FiniteActionHistory C)
    (hc : collect age old (closedHistory t h) ≠ none) : partyEnd r old h ≤ t := by
  cases old with
  | some q => simp [partyEnd]
  | none =>
    cases hs : firstSlot (closedHistory t h) with
    | none => simp [collect, hs] at hc
    | some q =>
      have ht := firstSlot_closed_le t h hs
      have he : firstSlot h = some q := by
        unfold firstSlot at hs ⊢
        split at hs
        · rename_i i hi
          have he := closedHistory_occupied t h hi
          rw [he] at hi hs
          simpa [hi] using hs
        · contradiction
      simpa [partyEnd, he] using (min_le_left q.1 r).trans ht

/-- Before a phase's end, observing the closed prefix preserves the
phase invariant. The proof works for every input code, not only native records. -/
theorem observe_valid {deadline minimum : ℝ≥0} {p : Phase A N Price}
    (hp : PhaseValid deadline minimum p) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) (ht : t < phaseEnd deadline p h) :
    PhaseValid deadline minimum (observe p t (fun a ↦ closedHistory t (h a))) := by
  have htr := ht.trans_le (phaseEnd_le deadline p h)
  have ha : p.2.1 + t < length deadline p.1 := by
    have hr := tsub_add_cancel_of_le hp.2.1.le
    calc p.2.1 + t < p.2.1 + (length deadline p.1 - p.2.1) := add_lt_add_right htr _
         _ = length deadline p.1 := by rw [add_comm, hr]
  refine ⟨hp.1, ha, ?_⟩
  cases he : p.1 with
  | inr idle => simp [observe, he]
  | inl offer =>
    have hv := hp.2.2
    rw [he] at hv
    simp only [observe, he]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      have hs : collect p.2.1 (p.2.2 offer.1) (closedHistory t (h offer.1)) ≠ none := by
        intro hs; exact hn (Or.inl (by simpa using hs))
      have hb : collect p.2.1 (p.2.2 offer.2.1) (closedHistory t (h offer.2.1)) ≠ none := by
        intro hb; exact hn (Or.inr (by simpa using hb))
      have hle : phaseEnd deadline p h ≤ t := by
        simp only [phaseEnd, he]
        exact max_le (partyEnd_le_of_collected _ _ _ _ _ hs)
          (partyEnd_le_of_collected _ _ _ _ _ hb)
      exact (not_lt_of_ge hle) ht
    · intro a q hq
      split_ifs at hq with ha
      · exact collect_time _ _ _ _ (hv.2.1 a) hq
    · intro a hs hb
      simp [hs, hb]

/-- A stored first act is exposed to the existing bilateral ledger as
one timed occupied slot; absent acts produce the existing empty record. -/
def firstHistory {C : Type*} : Option (ℝ≥0 × C) → FiniteActionHistory C
  | none => emptyHistory C
  | some q => ⟨fun k ↦ if k = 0 then (q.1, .inl q.2) else emptyActionSlot C,
      ⟨1, fun k hk ↦ by simp [show k ≠ 0 by omega]⟩⟩

variable [DecidableEq A]

/-- 18.11: settlement is the existing physical ledger operation on the
collected first acts. Idle phases leave the ledger for the stream's own packets. -/
def settle (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (ledger : Bilateral.Ledger A) (p : Phase A N Price) : Bilateral.Ledger A :=
  match p.1 with
  | .inl offer => Bilateral.settle price offer ledger accept (fun a ↦ firstHistory (p.2.2 a))
  | .inr _ => ledger

variable {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

/-- 18.11: one chronological replay with a finite recursion budget.
At each phase end the stream is advanced on the closed record, settlement
is computed, and the primitive jump selects the next fresh phase. The
zero-budget branch is a total fallback. The lemmas below prove sufficient
fuel, phase validity and composition for the constructed market advance. -/
def replayFuel (stream : HomogeneousGroupWorld I G) (deadline : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price) :
    ℕ → Memory stream.world.Memory A N Price →
      (J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) → ℝ≥0 →
      ((a : A) → FiniteActionHistory (Fin (N a))) → Memory stream.world.Memory A N Price
  | 0, m, _, _, _ => m
  | fuel + 1, m, w, t, history =>
    let e := phaseEnd deadline m.2.2 history
    if t < e then
      let past := fun a ↦ closedHistory t (history a)
      (stream.advance m.1 w t past, m.2.1, observe m.2.2 t past)
    else
      let past := fun a ↦ closedHistory e (history a)
      let endPhase := observe m.2.2 e past
      let next := jump (stream.advance m.1 w e past) (settle price accept m.2.1 endPhase) endPhase
      replayFuel stream deadline price accept jump fuel
        (next.1, next.2.1, fresh next.2.2)
        (fun j ↦ SourceReplay.shifted e (w j)) (t - e)
        (fun a ↦ laterHistory e (history a))

/-- Every finite replay level preserves the phase invariant, including
the total zero-fuel branch. The jump only supplies the next primitive plan. -/
theorem replayFuel_valid (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (hd : 0 < deadline) (hm : 0 < minimum)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price)
    (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)
    (fuel : ℕ) (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    PhaseValid deadline minimum
      (replayFuel stream deadline price accept jump fuel m w t h).2.2 := by
  induction fuel generalizing m w t h with
  | zero => exact hv
  | succ fuel ih =>
    simp only [replayFuel]
    split_ifs with ht
    · exact observe_valid hv t h ht
    · exact ih _ (fresh_valid hd hm (hj _ _ _)) _ _ _

variable [Fintype A]

/-- An unfinished party completing before the remaining deadline has
an occupied first slot in the closed record at completion. -/
theorem missing_party_consumed {C : Type*} (r e : ℝ≥0) (h : FiniteActionHistory C)
    (he : e < r) (hp : partyEnd r none h ≤ e) :
    ∃ i, ((closedHistory e h).val 0).2 = .inl i := by
  unfold partyEnd firstSlot at hp
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hp
  cases hs : (h.val 0).2 with
  | inr u => simp only [hs] at hp; exact False.elim ((not_lt_of_ge hp) he)
  | inl i =>
    simp only [hs] at hp
    have ht : (h.val 0).1.toNNReal ≤ e := (min_le_iff.mp hp).resolve_right
      (not_le_of_gt he)
    exact ⟨i, (closedHistory_slot e h 0 i).mpr
      ⟨Real.toNNReal_le_iff_le_coe.mp ht, hs⟩⟩

omit [DecidableEq A] [Fintype A] in
/-- Ending a valid phase before its timeout consumes at least one act.
It cannot be an idle phase, or a pair whose two acts were both stored already. -/
theorem phaseEnd_consumes {deadline minimum : ℝ≥0} {p : Phase A N Price}
    (hp : PhaseValid deadline minimum p)
    (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (he : phaseEnd deadline p h < length deadline p.1 - p.2.1) :
    ∃ a i, ((closedHistory (phaseEnd deadline p h) (h a)).val 0).2 = .inl i := by
  cases hv : p.1 with
  | inr idle => simp [phaseEnd, hv] at he
  | inl offer =>
    have ho := hp.2.2
    rw [hv] at ho
    rcases ho.1 with hs | hb
    · refine ⟨offer.1, missing_party_consumed _ _ _ he ?_⟩
      simpa only [phaseEnd, hv, hs] using
        (le_max_left (partyEnd (length deadline p.1 - p.2.1) none (h offer.1))
          (partyEnd (length deadline p.1 - p.2.1) (p.2.2 offer.2.1) (h offer.2.1)))
    · refine ⟨offer.2.1, missing_party_consumed _ _ _ he ?_⟩
      simpa only [phaseEnd, hv, hb] using
        (le_max_right (partyEnd (length deadline p.1 - p.2.1) (p.2.2 offer.1) (h offer.1))
          (partyEnd (length deadline p.1 - p.2.1) none (h offer.2.1)))

/-- The replay's decreasing natural potential counts remaining acts,
full minimum intervals, and a possibly already-aged first phase. -/
def potential (deadline minimum : ℝ≥0) (p : Phase A N Price) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) : ℕ :=
  2 * (∑ a, nextIndex (h a)) +
    2 * ⌈(t : ℝ) / min (deadline : ℝ) minimum⌉₊ + (if p.2.1 = 0 then 0 else 1) + 1

/-- Consuming at least a minimum interval lowers the ceiling count.
Both elapsed times are nonnegative; no rounding assumption is used. -/
theorem ceil_duration_decreases {δ e t : ℝ≥0} (hd : 0 < δ) (he : δ ≤ e)
    (ht : e ≤ t) : ⌈((t - e : ℝ≥0) : ℝ) / δ⌉₊ < ⌈(t : ℝ) / δ⌉₊ := by
  have hd' : (0 : ℝ) < δ := hd
  have he' : (δ : ℝ) ≤ e := he
  have ht' : (e : ℝ) ≤ t := ht
  have hsub : (((t - e : ℝ≥0) : ℝ) / δ) ≤ (t : ℝ) / δ - 1 := by
    have hb := div_le_div_of_nonneg_right he' hd'.le
    rw [div_self hd'.ne'] at hb
    rw [NNReal.coe_sub ht, sub_div]
    linarith
  have hceil := Nat.ceil_mono hsub
  rw [Nat.ceil_sub_one] at hceil
  have hpos : 0 < ⌈(t : ℝ) / δ⌉₊ := Nat.ceil_pos.mpr
    (div_pos (hd'.trans_le (he'.trans ht')) hd')
  omega

omit [DecidableEq A] in
/-- At every completed valid phase the potential strictly
decreases on the rebased record and the fresh phase returned by the rule. -/
theorem potential_decreases {deadline minimum : ℝ≥0} (hd : 0 < deadline)
    (hm : 0 < minimum) {p : Phase A N Price} (hp : PhaseValid deadline minimum p)
    (t : ℝ≥0) (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (hh : ∀ a, ChronologicalHistory (h a)) (he : phaseEnd deadline p h ≤ t)
    (plan : Plan A Price) :
    potential deadline minimum (fresh (N := N) plan) (t - phaseEnd deadline p h)
      (fun a ↦ laterHistory (phaseEnd deadline p h) (h a)) <
      potential deadline minimum p t h := by
  let e := phaseEnd deadline p h
  have hcount : (∑ a, nextIndex (laterHistory e (h a))) ≤ ∑ a, nextIndex (h a) :=
    Finset.sum_le_sum (fun a _ ↦ nextIndex_later_le (hh a) e)
  have hceil : ⌈((t - e : ℝ≥0) : ℝ) / min (deadline : ℝ) minimum⌉₊ ≤
      ⌈(t : ℝ) / min (deadline : ℝ) minimum⌉₊ := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (by exact_mod_cast tsub_le_self :
      ((t - e : ℝ≥0) : ℝ) ≤ t) (le_min deadline.2 minimum.2)
  by_cases hlt : e < length deadline p.1 - p.2.1
  · obtain ⟨a, i, hi⟩ := phaseEnd_consumes hp h hlt
    have hstrict : (∑ a, nextIndex (laterHistory e (h a))) < ∑ a, nextIndex (h a) := by
      apply Finset.sum_lt_sum (fun a _ ↦ nextIndex_later_le (hh a) e)
      exact ⟨a, Finset.mem_univ _, nextIndex_later_lt (hh a) e hi⟩
    dsimp only [e] at hcount hceil hstrict
    simp only [potential, fresh, ite_true]
    split_ifs <;> omega
  · have hend : e = length deadline p.1 - p.2.1 :=
      le_antisymm (phaseEnd_le _ _ _) (le_of_not_gt hlt)
    by_cases ha : p.2.1 = 0
    · have hδ : min deadline minimum ≤ e := by
        rw [hend, ha, tsub_zero]
        cases hv : p.1 with
        | inl offer => exact min_le_left _ _
        | inr idle =>
          have hplan := hp.1
          rw [hv] at hplan
          exact (min_le_right _ _).trans hplan.1
      have hstrict := ceil_duration_decreases (lt_min hd hm) hδ he
      simp only [NNReal.coe_min] at hstrict
      dsimp only [e] at hcount hceil hstrict
      simp only [potential, fresh, ha, ite_true]
      omega
    · dsimp only [e] at hcount hceil
      simp only [potential, fresh, ha, ite_true, ite_false]
      omega

/-- 18.11: the finite replay budget counts all input acts and positive-length
timeout/idle intervals. potential_le_budget and replayFuel_stable below
prove its adequacy from primitive data. -/
def budget (deadline minimum t : ℝ≥0)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : ℕ :=
  2 * ((∑ a, nextIndex (history a)) + ⌈(t : ℝ) / min (deadline : ℝ) minimum⌉₊) + 3

/-- 18.11: the chronological market advance from primitive data.
Its proved laws below construct the homogeneous world in MarketWorld. -/
def replay (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price)
    (m : Memory stream.world.Memory A N Price)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : Memory stream.world.Memory A N Price :=
  replayFuel stream deadline price accept jump (budget deadline minimum t history) m w t history

section ReplayLaws
variable (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
  (hd : 0 < deadline) (hm : 0 < minimum)
  (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
  (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
    stream.world.Memory × Bilateral.Ledger A × Plan A Price)
  (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)

omit [DecidableEq A] in
/-- The computed budget dominates the phase-dependent potential. -/
theorem potential_le_budget (p : Phase A N Price) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    potential deadline minimum p t h ≤ budget deadline minimum t h := by
  unfold potential budget
  split_ifs <;> omega

include hd hm hj in
/-- Every fuel at least the potential computes exactly the same replay.
This proves adequacy without assuming termination or composition. -/
theorem replayFuel_stable (k l : ℕ) (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (hh : ∀ a, ChronologicalHistory (h a))
    (hk : potential deadline minimum m.2.2 t h ≤ k)
    (hl : potential deadline minimum m.2.2 t h ≤ l) :
    replayFuel stream deadline price accept jump k m w t h =
      replayFuel stream deadline price accept jump l m w t h := by
  induction k generalizing l m w t h with
  | zero => have : 0 < potential deadline minimum m.2.2 t h := by unfold potential; omega
            omega
  | succ k ih =>
    cases l with
    | zero => have : 0 < potential deadline minimum m.2.2 t h := by unfold potential; omega
              omega
    | succ l =>
      simp only [replayFuel]
      split_ifs with ht
      · rfl
      · have he := le_of_not_gt ht
        have hdec := potential_decreases hd hm hv t h hh he
        apply ih
        · exact fresh_valid hd hm (hj _ _ _)
        · exact fun a ↦ (closed_later_cutValid (hh a) _).2.2.1
        · have := hdec (jump
            (stream.advance m.1 w (phaseEnd deadline m.2.2 h)
              (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a)))
            (settle price accept m.2.1
              (observe m.2.2 (phaseEnd deadline m.2.2 h)
                (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a))))
            (observe m.2.2 (phaseEnd deadline m.2.2 h)
              (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a)))).2.2
          exact Nat.le_of_lt_succ (lt_of_lt_of_le this hk)
        · have := hdec (jump
            (stream.advance m.1 w (phaseEnd deadline m.2.2 h)
              (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a)))
            (settle price accept m.2.1
              (observe m.2.2 (phaseEnd deadline m.2.2 h)
                (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a))))
            (observe m.2.2 (phaseEnd deadline m.2.2 h)
              (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a)))).2.2
          exact Nat.le_of_lt_succ (lt_of_lt_of_le this hl)

/-- The replay's equation before the next phase end has no fuel. -/
theorem replay_stop (m : Memory stream.world.Memory A N Price)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (ht : t < phaseEnd deadline m.2.2 h) :
    replay stream deadline minimum price accept jump m w t h =
      (stream.advance m.1 w t (fun a ↦ closedHistory t (h a)),
        m.2.1, observe m.2.2 t (fun a ↦ closedHistory t (h a))) := by
  simp [replay, budget, show ∀ n : ℕ, n + 3 = (n + 2) + 1 by omega,
    replayFuel, ht]

/-- The computed post-settlement memory: advance the stream on the
closed record, settle the physical ledger, then apply its primitive rule. -/
def nextMemory (m : Memory stream.world.Memory A N Price)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ))
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    Memory stream.world.Memory A N Price :=
  let e := phaseEnd deadline m.2.2 h
  let past := fun a ↦ closedHistory e (h a)
  let phase := observe m.2.2 e past
  let next := jump (stream.advance m.1 w e past) (settle price accept m.2.1 phase) phase
  (next.1, next.2.1, fresh next.2.2)

include hd hm hj in
/-- The replay's equation at or after a phase end has no fuel. -/
theorem replay_step (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (hh : ∀ a, ChronologicalHistory (h a)) (ht : phaseEnd deadline m.2.2 h ≤ t) :
    replay stream deadline minimum price accept jump m w t h =
      replay stream deadline minimum price accept jump
        (nextMemory stream deadline price accept jump m w h)
        (fun j ↦ SourceReplay.shifted (phaseEnd deadline m.2.2 h) (w j))
        (t - phaseEnd deadline m.2.2 h)
        (fun a ↦ laterHistory (phaseEnd deadline m.2.2 h) (h a)) := by
  have hb : 0 < budget deadline minimum t h := by unfold budget; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  conv_lhs => unfold replay; rw [hk, replayFuel, ite_eq_right (not_lt_of_ge ht)]
  change replayFuel stream deadline price accept jump k
    (nextMemory stream deadline price accept jump m w h) _ _ _ = _
  unfold replay
  apply replayFuel_stable stream deadline minimum hd hm price accept jump hj
  · exact fresh_valid hd hm (hj _ _ _)
  · exact fun a ↦ (closed_later_cutValid (hh a) _).2.2.1
  · have hdec := potential_decreases hd hm hv t h hh ht
      (nextMemory stream deadline price accept jump m w h).2.2.1
    have hbudget := potential_le_budget deadline minimum m.2.2 t h
    rw [hk] at hbudget
    exact Nat.le_of_lt_succ (lt_of_lt_of_le hdec hbudget)
  · exact potential_le_budget _ _ _ _ _

include hd hm hj in
/-- The replay's output belongs to the required valid-phase
memory type for every record and every source path. -/
theorem replay_valid (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    PhaseValid deadline minimum (replay stream deadline minimum price accept jump m w t h).2.2 :=
  replayFuel_valid stream deadline minimum hd hm price accept jump hj _ m hv w t h

include hd hm hj in
/-- 18.11: the constructed replay composes at every cut-valid cut,
including a cut inside an offer or idle phase. All sources are arbitrary;
the proof uses the stream's existing law and the proved finite budget. -/
theorem replay_compose (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (c t : ℝ≥0)
    (past future : (a : A) → FiniteActionHistory (Fin (N a)))
    (hcut : ∀ a, CutValid c (past a) (future a)) :
    replay stream deadline minimum price accept jump m w (c + t)
        (fun a ↦ joinHistory c (past a) (future a)) =
      replay stream deadline minimum price accept jump
        (replay stream deadline minimum price accept jump m w c past)
        (fun j ↦ SourceReplay.shifted c (w j)) t future := by
  generalize hn : potential deadline minimum m.2.2 (c + t)
    (fun a ↦ joinHistory c (past a) (future a)) = n
  induction n using Nat.strong_induction_on generalizing m w c t past future with
  | h n ih =>
    let joined := fun a ↦ joinHistory c (past a) (future a)
    have hp a := (hcut a).1
    have hf a := (hcut a).2.2.1
    have hall a : ChronologicalHistory (joined a) :=
      joinHistory_valid c c.2 _ _ (hp a) (hf a) (hcut a).2.1 (hcut a).2.2.2
    have hclosed : (fun a ↦ closedHistory c (past a)) = past := by
      funext a
      exact closedHistory_eq_of_before (hp a) c (hcut a).2.1
    let e := phaseEnd deadline m.2.2 past
    by_cases he : e ≤ c
    · have hend : phaseEnd deadline m.2.2 joined = e :=
        phaseEnd_join_before deadline m.2.2 c past future hcut he
      have hcclosed : (fun a ↦ closedHistory e (joined a)) =
          (fun a ↦ closedHistory e (past a)) := by
        funext a
        exact closedHistory_join_before (hcut a) e (by exact_mod_cast he)
      have hnext : nextMemory stream deadline price accept jump m w joined =
          nextMemory stream deadline price accept jump m w past := by
        simp only [nextMemory, hend, hcclosed]
        rfl
      let next := nextMemory stream deadline price accept jump m w past
      have hnextvalid : PhaseValid deadline minimum next.2.2 :=
        fresh_valid hd hm (hj _ _ _)
      have hrest : (fun a ↦ laterHistory e (joined a)) =
          (fun a ↦ joinHistory (c - e : ℝ≥0) (laterHistory e (past a)) (future a)) := by
        funext a
        simpa only [NNReal.coe_sub he] using
          laterHistory_join_before (hcut a) e (show (e : ℝ) ≤ c from he)
      have htime : c + t - e = (c - e) + t := by
        apply NNReal.eq
        simp only [NNReal.coe_sub (he.trans le_self_add), NNReal.coe_sub he, NNReal.coe_add]
        ring
      have hrestcut a : CutValid (c - e : ℝ≥0) (laterHistory e (past a)) (future a) := by
        simpa only [NNReal.coe_sub he] using (hcut a).laterHistory e
      have hless : potential deadline minimum next.2.2 ((c - e) + t)
          (fun a ↦ joinHistory (c - e : ℝ≥0) (laterHistory e (past a)) (future a)) < n := by
        rw [← hn, ← htime, ← hrest]
        have hdec := potential_decreases hd hm hv (c + t) joined hall
          (hend.trans_le (he.trans le_self_add)) next.2.2.1
        rw [hend] at hdec
        exact hdec
      have hrec := ih _ hless next hnextvalid
        (fun j ↦ SourceReplay.shifted e (w j)) (c - e) t
        (fun a ↦ laterHistory e (past a)) future hrestcut rfl
      have hsource : (fun j ↦ SourceReplay.shifted (c - e) (SourceReplay.shifted e (w j))) =
          (fun j ↦ SourceReplay.shifted c (w j)) := by
        funext j
        rw [SourceReplay.shifted_shifted, add_tsub_cancel_of_le he]
      rw [replay_step stream deadline minimum hd hm price accept jump hj m hv w (c + t)
        joined hall (hend.trans_le (he.trans le_self_add)),
        replay_step stream deadline minimum hd hm price accept jump hj m hv w c past hp he]
      simpa only [hend, hnext, hrest, htime, hsource] using hrec
    · have he' : c < e := lt_of_not_ge he
      let middle : Memory stream.world.Memory A N Price :=
        (stream.advance m.1 w c past, m.2.1, observe m.2.2 c past)
      have hmiddle : replay stream deadline minimum price accept jump m w c past = middle := by
        rw [replay_stop stream deadline minimum price accept jump m w c past he', hclosed]
      have hmvalid : PhaseValid deadline minimum middle.2.2 := by
        rw [← hmiddle]
        exact replay_valid stream deadline minimum hd hm price accept jump hj m hv w c past
      have hend : phaseEnd deadline m.2.2 joined =
          c + phaseEnd deadline middle.2.2 future :=
        phaseEnd_join_after deadline m.2.2 c past future hcut he'
      have hcafter (s : ℝ≥0) : (fun a ↦ closedHistory (c + s : ℝ≥0) (joined a)) =
          (fun a ↦ joinHistory c (past a) (closedHistory s (future a))) := by
        funext a
        exact closedHistory_join_after (hcut a) s s.2
      have hs (s : ℝ≥0) :
          stream.advance m.1 w (c + s) (fun a ↦ closedHistory (c + s : ℝ≥0) (joined a)) =
            stream.advance middle.1 (fun j ↦ SourceReplay.shifted c (w j)) s
              (fun a ↦ closedHistory s (future a)) := by
        rw [hcafter s]
        exact stream.compose _ _ _ _ _ _ (fun a ↦ (hcut a).closedHistory s)
      have ho (s : ℝ≥0) : observe m.2.2 (c + s)
          (fun a ↦ closedHistory (c + s : ℝ≥0) (joined a)) =
            observe middle.2.2 s (fun a ↦ closedHistory s (future a)) := by
        rw [hcafter s]
        exact (observe_join _ c s past (fun a ↦ closedHistory s (future a))
          (fun a ↦ (hcut a).closedHistory s)).symm
      rw [hmiddle]
      by_cases ht : t < phaseEnd deadline middle.2.2 future
      · rw [replay_stop stream deadline minimum price accept jump m w (c + t) joined
          (hend ▸ add_lt_add_right ht c),
          replay_stop stream deadline minimum price accept jump middle _ t future ht]
        rw [hs t, ho t]
      · have ht' := le_of_not_gt ht
        have hnext : nextMemory stream deadline price accept jump m w joined =
            nextMemory stream deadline price accept jump middle
              (fun j ↦ SourceReplay.shifted c (w j)) future := by
          simp only [nextMemory, hend, hs, ho]
          rfl
        have hrest : (fun a ↦ laterHistory (phaseEnd deadline m.2.2 joined) (joined a)) =
            (fun a ↦ laterHistory (phaseEnd deadline middle.2.2 future) (future a)) := by
          rw [hend]
          funext a
          exact laterHistory_join_after (hcut a) _ (NNReal.coe_nonneg _)
        rw [replay_step stream deadline minimum hd hm price accept jump hj m hv w (c + t)
          joined hall (hend ▸ add_le_add_right ht' c),
          replay_step stream deadline minimum hd hm price accept jump hj middle hmvalid _ t
            future hf ht']
        rw [hnext, hrest, hend, add_tsub_add_eq_tsub_left]
        congr 1
        funext j
        exact (SourceReplay.shifted_shifted c _ (w j)).symm

/-- The replay has the class's zero-time law on valid phases and sources
starting at zero. No chronological restriction is needed on the empty record. -/
theorem replay_zero (m : Memory stream.world.Memory A N Price)
    (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (hw : ∀ j, w j 0 = 0) :
    replay stream deadline minimum price accept jump m w 0
      (fun a ↦ emptyHistory (Fin (N a))) = m := by
  have he : 0 < phaseEnd deadline m.2.2 (fun a ↦ emptyHistory (Fin (N a))) := by
    rw [phaseEnd_empty hv]
    exact tsub_pos_of_lt hv.2.1
  rw [replay_stop stream deadline minimum price accept jump m w 0 _ he]
  have hclosed : (fun a ↦ closedHistory (0 : ℝ≥0) (emptyHistory (Fin (N a)))) =
      (fun a ↦ emptyHistory (Fin (N a))) := by
    funext a
    apply Subtype.ext
    funext k
    simp [closedHistory, emptyHistory, emptyActionSlot]
  rw [hclosed, stream.zero _ _ hw, observe_zero_empty hv]

omit [DecidableEq A] [Fintype A] in
/-- The stream's existing prefix law also removes a truncation later
than the current read. This is an algebraic consequence of that law. -/
theorem stream_advance_stopped (m : stream.world.Memory)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (e t : ℝ≥0) (he : e ≤ t)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    stream.advance m (fun j ↦ SourceReplay.stopped t (w j)) e h = stream.advance m w e h := by
  rw [← stream.source_prefix m (fun j ↦ SourceReplay.stopped t (w j)) e h]
  simp only [SourceReplay.stopped_stopped he]
  exact stream.source_prefix m w e h

omit [Fintype A] in
/-- Every fuel level reads only the source prefix up to elapsed time.
The recursive shift uses exactly the remaining truncation. -/
theorem replayFuel_source_prefix (fuel : ℕ) (m : Memory stream.world.Memory A N Price)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    replayFuel stream deadline price accept jump fuel m
      (fun j ↦ SourceReplay.stopped t (w j)) t h =
      replayFuel stream deadline price accept jump fuel m w t h := by
  induction fuel generalizing m w t h with
  | zero => rfl
  | succ fuel ih =>
    simp only [replayFuel]
    split_ifs with ht
    · rw [stream.source_prefix]
    · rw [stream_advance_stopped stream _ _ _ _ (le_of_not_gt ht)]
      simp only [SourceReplay.shifted_stopped (le_of_not_gt ht)]
      exact ih _ _ _ _

/-- The computed budget reads no source, so the full replay has the
class's source-prefix law on every record. -/
theorem replay_source_prefix (m : Memory stream.world.Memory A N Price)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    replay stream deadline minimum price accept jump m
      (fun j ↦ SourceReplay.stopped t (w j)) t h =
      replay stream deadline minimum price accept jump m w t h :=
  replayFuel_source_prefix stream deadline price accept jump _ _ _ _ _

end ReplayLaws

/-- 18.11: the exact composition obligation for the computed replay.
All antecedents are primitive positive lengths, valid next plans, ordinary
phase memories and the class's cut-valid input records. It is proved by
`compositionObligation`, never supplied as a construction hypothesis. -/
def CompositionObligation (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price) : Prop :=
  0 < deadline → 0 < minimum →
    (∀ s ledger phase, PlanValid deadline minimum (jump s ledger phase).2.2) →
    ∀ m : Memory stream.world.Memory A N Price, PhaseValid deadline minimum m.2.2 →
    ∀ (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ)) (c t : ℝ≥0)
      (past future : (a : A) → FiniteActionHistory (Fin (N a))),
      (∀ a, CutValid c (past a) (future a)) →
      replay stream deadline minimum price accept jump m w (c + t)
          (fun a ↦ joinHistory c (past a) (future a)) =
        replay stream deadline minimum price accept jump
          (replay stream deadline minimum price accept jump m w c past)
          (fun j ↦ SourceReplay.shifted c (w j)) t future

/-- 18.11: L24b's exact composition obligation, with only L24c's permitted
idle upper bound, follows from the constructed replay's proved equations. -/
theorem compositionObligation (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price) :
    CompositionObligation stream deadline minimum price accept jump := by
  intro hd hm hj m hv w c t past future hcut
  exact replay_compose stream deadline minimum hd hm price accept jump hj m hv w c t past future
    hcut

end
end MindFormal.MarketReplay
