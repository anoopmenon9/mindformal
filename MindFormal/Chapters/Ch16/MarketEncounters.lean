import MindFormal.Chapters.Ch16.MarketWorld
import MindFormal.Run.HomogeneousCompletion
import MindFormal.Run.CompletedBilateral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable firstSpace

/-- The segment's existing censor at a nonnegative time is exactly the
closed record used by market replay, including an act at the cut. -/
theorem censor_eq_closed {C : Type*} (t : ℝ≥0) (h : FiniteActionHistory C) :
    censorHistory (t : WithTop ℝ≥0) h = closedHistory t h := by
  apply Subtype.ext
  funext k
  simp only [censorHistory_val, slotTime, WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe, closedHistory]

/-- Closing a closed record at the same time retains precisely its slots. -/
theorem closed_closed {C : Type*} (t : ℝ) (h : FiniteActionHistory C) :
    closedHistory t (closedHistory t h) = closedHistory t h := by
  apply Subtype.ext
  funext k
  by_cases ht : (h.val k).1 ≤ t <;> simp [closedHistory, ht, emptyActionSlot]

/-- No act remains after a record closed at the phase end. -/
theorem later_closed {C : Type*} (t : ℝ) {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) :
    laterHistory t (closedHistory t h) = emptyHistory C := by
  have hc := closedHistory_chronological hh t
  have hn := nextIndex_closed_add_later hc t
  rw [closed_closed] at hn
  have hz : nextIndex (laterHistory t (closedHistory t h)) = 0 := by omega
  apply Subtype.ext
  funext k
  exact chronological_after_next (closed_later_cutValid hc t).2.2.1 (by omega)

/-- Closing at or after a party's capped end does not change that end. -/
theorem partyEnd_closed {C : Type*} (r t : ℝ≥0) (old : Option (ℝ≥0 × C))
    (h : FiniteActionHistory C) (he : partyEnd r old h ≤ t) :
    partyEnd r old (closedHistory t h) = partyEnd r old h := by
  cases old with
  | some q => simp [partyEnd]
  | none =>
    by_cases ht : (h.val 0).1 ≤ t
    · simp [partyEnd, firstSlot, closedHistory, ht]
    · cases hs : (h.val 0).2 with
      | inr u => simp [partyEnd, firstSlot, closedHistory, ht, hs, emptyActionSlot]
      | inl i =>
        have hgt : t < (h.val 0).1.toNNReal :=
          Real.lt_toNNReal_iff_coe_lt.mpr (lt_of_not_ge ht)
        have hmin : min (h.val 0).1.toNNReal r ≤ t := by
          simpa [partyEnd, firstSlot, hs] using he
        have hr : r ≤ t := (min_le_iff.mp hmin).resolve_left (not_le.mpr hgt)
        simp [partyEnd, firstSlot, closedHistory, ht, hs, emptyActionSlot,
          min_eq_right (hr.trans hgt.le)]

variable {A Price : Type*} {N : A → ℕ}

/-- Closing at or after a phase's end preserves that exact end. -/
theorem phaseEnd_closed (deadline t : ℝ≥0) (p : Phase A N Price)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) (he : phaseEnd deadline p h ≤ t) :
    phaseEnd deadline p (fun a ↦ closedHistory t (h a)) = phaseEnd deadline p h := by
  cases hp : p.1 with
  | inr idle => simp [phaseEnd, hp]
  | inl offer =>
    have he' := he
    simp only [phaseEnd, hp, max_le_iff] at he'
    simp only [phaseEnd, hp,
      partyEnd_closed _ t _ _ he'.1, partyEnd_closed _ t _ _ he'.2]

variable [Fintype A] [Nonempty A] [DecidableEq A]
  {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

omit [Fintype A] [Nonempty A] [DecidableEq A] in
/-- A first act collected from a fresh phase retains exactly the original
record's taught acceptance label, including absence. -/
theorem firstAccepts_collect_zero (a : A) (accept : Fin (N a) → Bool)
    (h : FiniteActionHistory (Fin (N a))) :
    Bilateral.firstAccepts accept (firstHistory (collect 0 none h)) =
      Bilateral.firstAccepts accept h := by
  cases hs : (h.val 0).2 <;>
    simp [Bilateral.firstAccepts, firstHistory, collect, firstSlot, hs,
      emptyHistory, emptyActionSlot]

omit [Fintype A] [Nonempty A] in
/-- From a fresh offered phase, settlement on the collected slots is
the existing bilateral ledger read on the whole closed native record. -/
theorem settle_observe_fresh (price : Price → ℝ)
    (accept : (a : A) → Fin (N a) → Bool) (offer : Bilateral.Offer A Price)
    (ledger : Bilateral.Ledger A) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    settle price accept ledger (observe (fresh (.inl offer)) t h) =
      Bilateral.settle price offer ledger accept h := by
  have ha : Bilateral.firstAccepts (accept offer.1)
      (firstHistory ((observe (fresh (.inl offer)) t h).2.2 offer.1)) =
      Bilateral.firstAccepts (accept offer.1) (h offer.1) := by
    simpa only [observe, fresh, Prod.fst, Prod.snd, true_or, ite_true] using
      firstAccepts_collect_zero offer.1 (accept offer.1) (h offer.1)
  have hb : Bilateral.firstAccepts (accept offer.2.1)
      (firstHistory ((observe (fresh (.inl offer)) t h).2.2 offer.2.1)) =
      Bilateral.firstAccepts (accept offer.2.1) (h offer.2.1) := by
    simpa only [observe, fresh, Prod.fst, Prod.snd, or_true, ite_true] using
      firstAccepts_collect_zero offer.2.1 (accept offer.2.1) (h offer.2.1)
  change Bilateral.settle price offer ledger accept
    (fun a ↦ firstHistory ((observe (fresh (.inl offer)) t h).2.2 a)) = _
  simp only [Bilateral.settle, Bilateral.Executes, ha, hb]
  split_ifs <;> rfl

attribute [local irreducible] replay replayFuel budget nextIndex

omit [Nonempty A] in
/-- At the exact phase end, the closed-record market advance settles,
applies the primitive jump once, and returns its fresh phase. The rebased
record is empty and shifted sources start at zero, so the zero law applies. -/
theorem replay_at_phaseEnd (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (hd : 0 < deadline) (hm : 0 < minimum)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price)
    (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)
    (m : Memory stream.world.Memory A N Price) (hv : PhaseValid deadline minimum m.2.2)
    (w : J ⊕ stream.world.Private → C(ℝ≥0, ℝ))
    (h : (a : A) → FiniteActionHistory (Fin (N a)))
    (hh : ∀ a, ChronologicalHistory (h a)) :
    replay stream deadline minimum price accept jump m w (phaseEnd deadline m.2.2 h)
      (fun a ↦ closedHistory (phaseEnd deadline m.2.2 h) (h a)) =
      nextMemory stream deadline price accept jump m w h := by
  let e := phaseEnd deadline m.2.2 h
  have he : phaseEnd deadline m.2.2 (fun a ↦ closedHistory e (h a)) = e :=
    phaseEnd_closed deadline e m.2.2 h le_rfl
  rw [replay_step stream deadline minimum hd hm price accept jump hj m hv w e
    (fun a ↦ closedHistory e (h a))
    (fun a ↦ closedHistory_chronological (hh a) e) he.le, he, tsub_self]
  have hl : (fun a ↦ laterHistory e (closedHistory e (h a))) =
      (fun a ↦ emptyHistory (Fin (N a))) := funext fun a ↦ later_closed e (hh a)
  rw [hl]
  rw [replay_zero stream deadline minimum price accept jump _
    (fresh_valid hd hm (hj _ _ _)) _ (by intro j; simp [SourceReplay.shifted])]
  simp only [nextMemory, he, closed_closed]
  rfl

end
end MindFormal.MarketReplay
