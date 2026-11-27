import MindFormal.Run.A699Shared.StrictHistoryCut
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set RetainedClock

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- The first search not consumed by the strict preparatory history. -/
def onsetIndex (S : NativeSchedule g f H ρ) (c : ℝ) : ℕ :=
  nextIndex (actionPast c (nativeActionHistory S))

theorem onset_search_time (S : NativeSchedule g f H ρ) (c : ℝ)
    {k : ℕ} {t : ℝ} {i : Fin N}
    (he : (S.search (onsetIndex S c + k)).event = some (t, i)) : c ≤ t := by
  have hs : ((nativeActionHistory S).val (onsetIndex S c + k)).2 = .inl i := by
    simp only [nativeActionHistory, he]
  have hh := after_strictPast (nativeActionHistory_chronological S) c
    (Nat.le_add_right _ _) hs
  change c ≤ (match (S.search (onsetIndex S c + k)).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, .inl p.2)).1 at hh
  simpa only [he] using hh

/-- No qualification in the unconsumed search lies strictly before the
cut. At the cut itself qualification is permitted and its priority is kept. -/
theorem onset_before (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    ∀ t ∈ Ico (S.release (onsetIndex S c)) c, ∀ i, g t i < 0 := by
  intro t ht i
  cases he : (S.search (onsetIndex S c)).event with
  | none => exact (S.search _).deferred he t ⟨ht.1, ht.2.le.trans hc⟩ i
  | some p =>
    have hp : c ≤ p.1 := onset_search_time S c (k := 0) (by simpa only [Nat.add_zero] using he)
    exact (S.search _).earliest p.1 p.2 he t ht.1 (ht.2.trans_le hp) i

/-- Construct the elapsed first search from the actual original search.
Its first-qualification, score maximum, priority, closed deadline and
deferral rules are inherited by proved restriction/translation. -/
def onsetSearch (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    NativeSearch (fun t ↦ g (c + t)) (fun t ↦ f (c + t))
      (max (S.release (onsetIndex S c)) c - c) (H - c) :=
  ((S.search (onsetIndex S c)).after c (onset_before S c hc)).shift c

theorem onsetSearch_event (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    (onsetSearch S c hc).event = (S.search (onsetIndex S c)).event.map
      (fun p ↦ (p.1 - c, p.2)) := rfl

/-- The original release at the strict prefix's computed endpoint is
exactly the release decoded from that prefix. -/
theorem onset_release (S : NativeSchedule g f H ρ) (c : ℝ) :
    release ρ (actionPast c (nativeActionHistory S)) = S.release (onsetIndex S c) := by
  cases hn : onsetIndex S c with
  | zero =>
    have hn' : nextIndex (actionPast c (nativeActionHistory S)) = 0 := hn
    simp only [release, hn', ite_true, S.initial_release]
  | succ k =>
    have hk : k < nextIndex (actionPast c (nativeActionHistory S)) := by
      change k < onsetIndex S c
      omega
    have hm := nextIndex_minimal (actionPast c (nativeActionHistory S)) hk
    obtain ⟨i, hi⟩ : ∃ i, ((actionPast c (nativeActionHistory S)).val k).2 = .inl i := by
      cases he : ((actionPast c (nativeActionHistory S)).val k).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (hm he)
    have hs := (strictPast_slot c (nativeActionHistory S) k i).mp hi
    cases he : (S.search k).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hs
    | some p =>
      have ht := strictPast_occupied c (nativeActionHistory S) hi
      have hn' : nextIndex (actionPast c (nativeActionHistory S)) = k + 1 := hn
      simp only [release, hn', Nat.add_one_sub_one, Nat.succ_ne_zero, ite_false]
      rw [ht]
      simpa only [nativeActionHistory, he] using (S.next_release k p.1 p.2 he).symm

theorem onset_release_nonneg (S : NativeSchedule g f H ρ) (c : ℝ) :
    0 ≤ S.release (onsetIndex S c) := by
  rw [← onset_release]
  unfold release
  split_ifs with hn
  · rfl
  · have hm := nextIndex_minimal (actionPast c (nativeActionHistory S))
      (show nextIndex (actionPast c (nativeActionHistory S)) - 1 <
        nextIndex (actionPast c (nativeActionHistory S)) by omega)
    obtain ⟨i, hi⟩ : ∃ i, ((actionPast c (nativeActionHistory S)).val
        (nextIndex (actionPast c (nativeActionHistory S)) - 1)).2 = .inl i := by
      cases he : ((actionPast c (nativeActionHistory S)).val
          (nextIndex (actionPast c (nativeActionHistory S)) - 1)).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (hm he)
    exact add_nonneg ((actionPast_chronological (nativeActionHistory_chronological S) c).1 _ i hi)
      S.positive_pause.le

theorem onsetSearch_release (S : NativeSchedule g f H ρ) (c : ℝ) :
    max (S.release (onsetIndex S c)) c - c =
      (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)) : ℝ) := by
  rw [NativeSearch.remaining_release, remainingRelease, onset_release]
  simp only [NNReal.coe_zero, max_eq_right (onset_release_nonneg S c), Real.coe_toNNReal']

/-- Every native event after strict preparation is the corresponding
original event translated by the cut. The retained release is computed
from the actual past. The formula includes an onset event, all later
refractory searches, priority, deadline events and no-act termination. -/
theorem onset_future_events (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) (k : ℕ) :
    (F.search k).event = (S.search (onsetIndex S c + k)).event.map
      (fun p ↦ (p.1 - c, p.2)) := by
  let j := onsetIndex S c
  let d := remainingRelease c ρ 0 (actionPast c (nativeActionHistory S))
  have hg (i) : ContinuousOn (fun t ↦ g t i) (Icc 0 H) := by
    simpa only [S.initial_release] using (S.search 0).continuous_guard i
  have hcont (r : ℝ) (i : Fin N) :
      ContinuousOn (fun t ↦ g (c + t) i) (Icc (max r (d : ℝ)) (H - c)) :=
    (hg i).comp (continuous_const.add continuous_id).continuousOn (by
      intro t ht
      have hd : 0 ≤ t := d.coe_nonneg.trans ((le_max_right _ _).trans ht.1)
      constructor <;> linarith [ht.2])
  change (F.search k).event = (S.search (j + k)).event.map _
  induction k with
  | zero =>
    let R := (F.search 0).fromResidual d (hcont _)
    have hr : max (F.release 0) (d : ℝ) = max (S.release j) c - c := by
      rw [F.initial_release, max_eq_right d.coe_nonneg]
      exact (onsetSearch_release S c).symm
    have hu := native_event_unique R ((onsetSearch S c hc).reindex rfl rfl hr.symm)
    rw [NativeSearch.reindex_event] at hu
    simpa only [R, NativeSearch.fromResidual, onsetSearch, NativeSearch.shift,
      NativeSearch.after, Nat.add_zero] using hu
  | succ k ih =>
    cases he : (S.search (j + k)).event with
    | none =>
      have hf : (F.search k).event = none := by simpa only [he, Option.map_none] using ih
      rw [F.terminal k hf, show j + (k + 1) = j + k + 1 by omega,
        S.terminal (j + k) he]
      rfl
    | some p =>
      rcases p with ⟨t, i⟩
      have hf : (F.search k).event = some (t - c, i) := by
        simpa only [he, Option.map_some] using ih
      have hd : (d : ℝ) ≤ t - c :=
        ((residualGuard_qualifies d _ _ _).mp ((F.search k).attained _ _ hf).2.2).1
      let R := (F.search (k + 1)).fromResidual d (hcont _)
      have hr : max (F.release (k + 1)) (d : ℝ) = S.release (j + (k + 1)) - c := by
        rw [F.next_release k (t - c) i hf,
          show j + (k + 1) = j + k + 1 by omega, S.next_release (j + k) t i he,
          max_eq_left (by linarith [S.positive_pause] : (d : ℝ) ≤ t - c + ρ)]
        ring
      have hu := native_event_unique R
        (((S.search (j + (k + 1))).shift c).reindex rfl rfl hr.symm)
      rw [NativeSearch.reindex_event] at hu
      exact hu

/-- The constructed native future is precisely the zero-inclusive
history split, so its measurable append recovers the actual original
history without duplicating or omitting any endpoint mark. -/
theorem onset_future_history (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    nativeActionHistory F = onsetHistory c (nativeActionHistory S) := by
  apply Subtype.ext
  funext k
  have he := onset_future_events S c hc0 hc F k
  change (match (F.search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, .inl p.2)) =
    shiftActionSlot (-c) (match (S.search (onsetIndex S c + k)).event with
      | none => emptyActionSlot (Fin N) | some p => (p.1, .inl p.2))
  rw [he]
  cases hs : (S.search (onsetIndex S c + k)).event with
  | none => rfl
  | some p => simp [shiftActionSlot, sub_eq_add_neg, add_comm]

end
end MindFormal.A699Shared
