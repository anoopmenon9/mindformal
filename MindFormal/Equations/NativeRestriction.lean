import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

/-!
02.12: restriction and horizon compatibility of actual native search records.
Guards are supplied continuous paths. These theorems prove the record part of
restriction; producing the guards through the coupled equation is separate.
-/

namespace MindFormal
noncomputable section
attribute [local instance] Classical.propDecidable
open Set

/-- 02.12: censor an optional timed event at a shorter closed horizon. -/
def censorNativeEvent {N : ℕ} (H : ℝ) : Option (ℝ × Fin N) → Option (ℝ × Fin N)
  | none => none
  | some p => if p.1 ≤ H then some p else none

/-- 02.12: a censored record equals a specified event exactly when the
original record has that event and its time is no later than the new horizon.
This retains endpoint events and applies to any finite set of labels. -/
theorem censorNativeEvent_some {N : ℕ} (H : ℝ) (e : Option (ℝ × Fin N))
    (p : ℝ × Fin N) : censorNativeEvent H e = some p ↔ e = some p ∧ p.1 ≤ H := by
  cases e with
  | none => simp [censorNativeEvent]
  | some q =>
    by_cases hq : q.1 ≤ H
    · simp [censorNativeEvent, hq]
      aesop
    · constructor
      · simp [censorNativeEvent, hq]
      · rintro ⟨he, ht⟩
        cases Option.some.inj he
        exact False.elim (hq ht)

/-- 02.12: restriction of a native search to a shorter closed horizon. -/
def restrictNativeSearch {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H K : ℝ}
    (hHK : H ≤ K) (search : NativeSearch guard score r K) : NativeSearch guard score r H where
  continuous_guard := fun i ↦ (search.continuous_guard i).mono (Icc_subset_Icc le_rfl hHK)
  event := censorNativeEvent H search.event
  attained := by
    intro t i he
    obtain ⟨he, ht⟩ := (censorNativeEvent_some H search.event (t, i)).mp he
    have ha := search.attained t i he
    exact ⟨ha.1, ht, ha.2.2⟩
  earliest := by
    intro t i he
    exact search.earliest t i ((censorNativeEvent_some H search.event (t, i)).mp he).1
  maximal := by
    intro t i he
    exact search.maximal t i ((censorNativeEvent_some H search.event (t, i)).mp he).1
  priority := by
    intro t i he
    exact search.priority t i ((censorNativeEvent_some H search.event (t, i)).mp he).1
  deferred := by
    intro he t ht i
    cases hs : search.event with
    | none => exact search.deferred hs t ⟨ht.1, ht.2.trans hHK⟩ i
    | some p =>
      have hp : H < p.1 := by
        by_contra hn
        have hpH : p.1 ≤ H := le_of_not_gt hn
        simp [censorNativeEvent, hs, hpH] at he
      exact search.earliest p.1 p.2 hs t ht.1 (ht.2.trans_lt hp) i

/-- 02.12: native first hits, ranking and priority are compatible across
closed horizons. Given two searches on the same guards/scores/release and
H<=K, the shorter record is exactly the longer record censored at H. -/
theorem native_search_horizon_compatible {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {r H K : ℝ} (hHK : H ≤ K)
    (left : NativeSearch guard score r H) (right : NativeSearch guard score r K) :
    left.event = censorNativeEvent H right.event := by
  exact native_event_unique left (restrictNativeSearch hHK right)

/-- 02.12, IV/V: all slots of native schedules are compatible across
horizons H<=K on identical guards, scores and positive pause. The proof derives
agreement of active releases and propagates terminal deferral; no event-time
or record agreement is assumed. Empty candidate sets and ties are included. -/
theorem native_schedule_horizon_compatible {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H K pause : ℝ} (hHK : H ≤ K)
    (left : NativeSchedule guard score H pause) (right : NativeSchedule guard score K pause) :
    ∀ n, (left.search n).event = censorNativeEvent H (right.search n).event := by
  have compare {r s : ℝ} (he : r = s)
      (l : NativeSearch guard score r H) (q : NativeSearch guard score s K) :
      l.event = censorNativeEvent H q.event := by
    subst s
    exact native_search_horizon_compatible hHK l q
  intro n
  induction n with
  | zero => exact compare (left.initial_release.trans right.initial_release.symm) _ _
  | succ n ih =>
    cases hl : (left.search n).event with
    | some p =>
      have hr := ((censorNativeEvent_some H (right.search n).event p).mp
        (ih.symm.trans hl)).1
      exact compare ((left.next_release n p.1 p.2 hl).trans
        (right.next_release n p.1 p.2 hr).symm) _ _
    | none =>
      rw [left.terminal n hl]
      cases hr : (right.search n).event with
      | none => simp [right.terminal n hr, censorNativeEvent]
      | some p =>
        have hp : H < p.1 := by
          by_contra hn
          simp [hl, hr, censorNativeEvent, le_of_not_gt hn] at ih
        cases hn : (right.search (n+1)).event with
        | none => rfl
        | some q =>
          have hq := (right.search (n+1)).attained q.1 q.2 hn
          rw [right.next_release n p.1 p.2 hr] at hq
          have hHq : ¬q.1 ≤ H := by linarith [hq.1, right.positive_pause]
          simp [censorNativeEvent, hHq]

/-- 02.12, IV: the native half-open focus pulse of two schedules on the
same guards/scores and pause agrees at every time t<=H of the shorter horizon
H<=K. This follows from censoring of the constructed records, including events
at H; it is not an assumed pulse consistency premise for the equation. -/
theorem native_pulse_horizon_compatible {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H K pause t : ℝ} (hHK : H ≤ K) (ht : t ≤ H)
    (left : NativeSchedule guard score H pause) (right : NativeSchedule guard score K pause)
    (i : Fin N) : nativeFocusPulse left t i = nativeFocusPulse right t i := by
  have he : (∃ n s, (left.search n).event = some (s, i) ∧ s ≤ t ∧ t < s+pause) ↔
      (∃ n s, (right.search n).event = some (s, i) ∧ s ≤ t ∧ t < s+pause) := by
    constructor
    · rintro ⟨n, s, hn, hst, hts⟩
      rw [native_schedule_horizon_compatible hHK left right n] at hn
      exact ⟨n, s, ((censorNativeEvent_some H _ (s, i)).mp hn).1, hst, hts⟩
    · rintro ⟨n, s, hn, hst, hts⟩
      refine ⟨n, s, ?_, hst, hts⟩
      rw [native_schedule_horizon_compatible hHK left right n]
      exact (censorNativeEvent_some H _ (s, i)).mpr ⟨hn, hst.trans ht⟩
  simp only [nativeFocusPulse, he]

end
end MindFormal
