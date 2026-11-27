import MindFormal.Equations.NativeShift
import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false

namespace MindFormal.RetainedClock
noncomputable section
open Set

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- The computed first absent slot is a genuinely deferred native search. -/
theorem native_next_none (S : NativeSchedule g f H ρ) :
    (S.search (nextIndex (nativeActionHistory S))).event = none := by
  have h := nextIndex_empty (nativeActionHistory S)
  change (match (S.search (nextIndex (nativeActionHistory S))).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).2 = Sum.inr () at h
  cases he : (S.search (nextIndex (nativeActionHistory S))).event with
  | none => rfl
  | some p => simp [he] at h

/-- The entering release decoded from an actual prefix is nonnegative,
including an empty prefix. Unused post-deferral release slots are not used. -/
theorem native_next_release_nonneg (S : NativeSchedule g f H ρ) :
    0 ≤ S.release (nextIndex (nativeActionHistory S)) := by
  by_cases hn : nextIndex (nativeActionHistory S) = 0
  · rw [hn, S.initial_release]
  · obtain ⟨t, i, hi⟩ := native_last_exists S hn
    have ht := native_event_time_lower S _ t i hi
    have hn' : nextIndex (nativeActionHistory S) - 1 + 1 =
        nextIndex (nativeActionHistory S) := by omega
    have hr := S.next_release _ t i hi
    rw [hn'] at hr
    rw [hr]
    have hp : 0 ≤ ((nextIndex (nativeActionHistory S) - 1 : ℕ) : ℝ) * ρ :=
      mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le
    linarith [S.positive_pause]

/-- The first future search is constructed from the full native schedule
and its closed prefix. Its index, elapsed release and cut exclusion are
derived; neither a future winner nor a clock compatibility premise is data. -/
def firstFuture (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    NativeSearch (fun t ↦ g (c + t)) (fun t ↦ f (c + t))
      (max (S.release (nextIndex (nativeActionHistory (S.closedPrefix c hc)))) c - c) (H - c) :=
  (S.search (nextIndex (nativeActionHistory (S.closedPrefix c hc)))).resume c hc
    (native_next_none (S.closedPrefix c hc))

/-- The first future marked event is exactly the corresponding original
event with c subtracted, with no duplicated event at the cut. -/
theorem firstFuture_event (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H)
    (t : ℝ) (i : Fin N) :
    (firstFuture S c hc).event = some (t - c, i) ↔
      (S.search (nextIndex (nativeActionHistory (S.closedPrefix c hc)))).event = some (t, i) :=
  NativeSearch.resume_event _ c hc _ t i

/-- The elapsed release is exactly L13's stored duration decoder on the
actual closed prefix. This bridges the translated search to the current
state's clock coordinate without storing absolute time or the prefix. -/
theorem firstFuture_release (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H) :
    max (S.release (nextIndex (nativeActionHistory (S.closedPrefix c hc)))) c - c =
      (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)) : ℝ) := by
  have hr := release_native (S.closedPrefix c hc)
  have hn := native_next_release_nonneg (S.closedPrefix c hc)
  change 0 ≤ S.release (nextIndex (nativeActionHistory (S.closedPrefix c hc))) at hn
  change release ρ (nativeActionHistory (S.closedPrefix c hc)) =
    S.release (nextIndex (nativeActionHistory (S.closedPrefix c hc))) at hr
  rw [NativeSearch.remaining_release, remainingRelease, hr]
  simp only [NNReal.coe_zero, max_eq_right hn, Real.coe_toNNReal']

/-- All future slots of a native clock are the original slots after the
closed prefix, with elapsed times. The comparison schedule uses exactly
the retained release gate, so the proof includes refractory compatibility,
deferral and priority. This identifies clocks on the same shifted guard and
score paths; it does not yet identify the physical continuation paths. -/
theorem future_events (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) (k : ℕ) :
    (F.search k).event =
      (S.search (nextIndex (nativeActionHistory (S.closedPrefix c hc)) + k)).event.map
        (fun p ↦ (p.1 - c, p.2)) := by
  let j := nextIndex (nativeActionHistory (S.closedPrefix c hc))
  let d := remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc))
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
      exact (firstFuture_release S c hc).symm
    have hu := native_event_unique R ((firstFuture S c hc).reindex rfl rfl hr.symm)
    rw [NativeSearch.reindex_event] at hu
    simpa only [R, NativeSearch.fromResidual, firstFuture, NativeSearch.resume,
      NativeSearch.shift, NativeSearch.after, Nat.add_zero] using hu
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

/-- Every present event in a closed prefix occurs at or before its cut,
and every original event there is retained, including a cut-time event. -/
theorem closed_event (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H)
    (k : ℕ) (t : ℝ) (i : Fin N) :
    ((S.closedPrefix c hc).search k).event = some (t, i) ↔
      (S.search k).event = some (t, i) ∧ t ≤ c :=
  censorNativeEvent_some c _ _

/-- A hit after the closed cut cannot lie in a retained prefix slot. -/
theorem future_index (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H)
    {k : ℕ} {t : ℝ} {i : Fin N} (he : (S.search k).event = some (t, i))
    (ht : c < t) : nextIndex (nativeActionHistory (S.closedPrefix c hc)) ≤ k := by
  by_contra hn
  have hm := nextIndex_minimal (nativeActionHistory (S.closedPrefix c hc))
    (lt_of_not_ge hn)
  have he' : ((S.closedPrefix c hc).search k).event = none := by
    change censorNativeEvent c (S.search k).event = none
    simp [he, censorNativeEvent, not_le.mpr ht]
  change (match ((S.closedPrefix c hc).search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).2 ≠ Sum.inr () at hm
  simp only [he', emptyActionSlot, ne_eq, not_true_eq_false] at hm

/-- No elapsed future slot duplicates an event belonging to the closed cut. -/
theorem future_strict (S : NativeSchedule g f H ρ) (c : ℝ) (hc : c ≤ H)
    (k : ℕ) {t : ℝ} {i : Fin N}
    (he : (S.search (nextIndex (nativeActionHistory (S.closedPrefix c hc)) + k)).event =
      some (t, i)) : c < t := by
  have hn := native_terminal_after (S.closedPrefix c hc)
    (nextIndex (nativeActionHistory (S.closedPrefix c hc)))
    (nextIndex (nativeActionHistory (S.closedPrefix c hc)) + k)
    (Nat.le_add_right _ _) (native_next_none (S.closedPrefix c hc))
  by_contra ht
  have hh := (closed_event S c hc _ t i).mpr ⟨he, le_of_not_gt ht⟩
  rw [hn] at hh
  contradiction

/-- The original focus coefficient is exactly the carried old pulse plus
the computed future pulses, with half-open expiry and the closed-cut event
convention. This holds at every nonnegative elapsed time, also past H. -/
theorem future_pulse (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    historyPulse ρ (nativeActionHistory S) (c + t) i =
      residualPulse (remainingPulse c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        ρ (nativeActionHistory F) t i := by
  have hold := remainingPulse_identity (S.closedPrefix c hc) 0 t ht i
  rw [residualPulse_expired _ _ _ _ _ (by simpa using add_nonneg hc0 ht)] at hold
  rw [residualPulse, ← hold]
  rw [historyPulse_native, historyPulse_native, historyPulse_native]
  have he : (∃ k u, (S.search k).event = some (u, i) ∧ u ≤ c + t ∧ c + t < u + ρ) ↔
      (∃ k u, ((S.closedPrefix c hc).search k).event = some (u, i) ∧
        u ≤ c + t ∧ c + t < u + ρ) ∨
      (∃ k u, (F.search k).event = some (u, i) ∧ u ≤ t ∧ t < u + ρ) := by
    constructor
    · rintro ⟨k, u, hu, hut, htu⟩
      by_cases huc : u ≤ c
      · exact Or.inl ⟨k, u, (closed_event S c hc k u i).mpr ⟨hu, huc⟩, hut, htu⟩
      · have hk := future_index S c hc hu (lt_of_not_ge huc)
        have hf := future_events S c hc0 hc hg F
          (k - nextIndex (nativeActionHistory (S.closedPrefix c hc)))
        rw [Nat.add_sub_of_le hk, hu, Option.map_some] at hf
        exact Or.inr ⟨_, u - c, hf, by linarith, by linarith⟩
    · rintro (⟨k, u, hu, hut, htu⟩ | ⟨k, u, hu, hut, htu⟩)
      · exact ⟨k, u, ((closed_event S c hc k u i).mp hu).1, hut, htu⟩
      · rw [future_events S c hc0 hc hg F k] at hu
        obtain ⟨⟨v, j⟩, hv, hp⟩ := Option.map_eq_some_iff.mp hu
        have hi : j = i := congrArg Prod.snd hp
        have htime : v - c = u := congrArg Prod.fst hp
        subst j
        exact ⟨_, v, hv, by linarith, by linarith⟩
  unfold nativeFocusPulse
  rw [he]
  by_cases hp : ∃ k u, ((S.closedPrefix c hc).search k).event = some (u, i) ∧
      u ≤ c + t ∧ c + t < u + ρ
  · rw [ite_eq_left (Or.inl hp), ite_eq_left hp]
    split_ifs <;> norm_num
  · by_cases hq : ∃ k u, (F.search k).event = some (u, i) ∧ u ≤ t ∧ t < u + ρ
    · rw [ite_eq_left (Or.inr hq), ite_eq_right hp, ite_eq_left hq]
      norm_num
    · rw [ite_eq_right (not_or.mpr ⟨hp, hq⟩), ite_eq_right hp, ite_eq_right hq]
      norm_num

end
end MindFormal.RetainedClock
