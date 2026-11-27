import MindFormal.Equations.NativeCore
set_option linter.style.header false

namespace MindFormal
noncomputable section
attribute [local instance] Classical.propDecidable

/-- 02.12, IV/V. A finite candidate family with guards continuous on nonnegative
time and a strictly positive pause has a complete native schedule on any real
horizon H. Ranking scores are arbitrary. Releases and first qualifying events
are constructed recursively; no event or selected label is assumed. This is
pathwise and needs neither probability nor a noise-amplitude restriction. -/
theorem native_schedule_exists {N : ℕ} (guard score : ℝ → Fin N → ℝ)
    (H pause : ℝ) (hp : 0 < pause)
    (hc : ∀ i, ContinuousOn (fun t ↦ guard t i) (Set.Ici 0)) :
    Nonempty (NativeSchedule guard score H pause) := by
  classical
  let chooseSearch (r : {r : ℝ // 0 ≤ r}) : NativeSearch guard score r H :=
    Classical.choice (native_search_exists guard score r H fun i ↦
      (hc i).mono fun _ ht ↦ r.property.trans ht.1)
  let step (r : {r : ℝ // 0 ≤ r}) : {r : ℝ // 0 ≤ r} :=
    match he : (chooseSearch r).event with
    | none => ⟨max H 0 + pause, by positivity⟩
    | some (t, i) => ⟨t + pause,
        add_nonneg (r.property.trans ((chooseSearch r).attained t i he).1) hp.le⟩
  let r : ℕ → {r : ℝ // 0 ≤ r} := fun n ↦ step^[n] ⟨0, le_rfl⟩
  have hr (n : ℕ) : r (n + 1) = step (r n) := Function.iterate_succ_apply' _ _ _
  refine ⟨{
    positive_pause := hp
    release := fun n ↦ r n
    initial_release := rfl
    search := fun n ↦ chooseSearch (r n)
    next_release := ?_
    terminal := ?_
  }⟩
  · intro n t i he
    simp only [hr, step]
    split <;> simp_all
  · intro n he
    have hrel : (r (n + 1) : ℝ) = max H 0 + pause := by
      simp only [hr, step]
      split <;> simp_all
    cases hn : (chooseSearch (r (n + 1))).event with
    | none => rfl
    | some p =>
      have ht := (chooseSearch (r (n + 1))).attained p.1 p.2 hn
      rw [hrel] at ht
      have := le_max_left H 0
      linarith [ht.1, ht.2.1]

/-- 02.12. For any supplied native schedule, the n-th recorded event occurs
no earlier than n times its positive refractory pause. This includes the first
event at zero as an allowed case and proves the separation needed for the finite-horizon count;
the path, guard and ranking functions are otherwise unrestricted. -/
theorem native_event_time_lower {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (schedule : NativeSchedule guard score H pause) :
    ∀ n t i, (schedule.search n).event = some (t, i) → (n : ℝ) * pause ≤ t := by
  intro n
  induction n with
  | zero =>
    intro t i he
    have ht := (schedule.search 0).attained t i he
    simpa [schedule.initial_release] using ht.1
  | succ n ih =>
    intro t i he
    cases hn : (schedule.search n).event with
    | none => simp [schedule.terminal n hn] at he
    | some p =>
      have hprev := ih p.1 p.2 hn
      have hrel := schedule.next_release n p.1 p.2 hn
      have ht := (schedule.search (n + 1)).attained t i he
      rw [hrel] at ht
      push_cast
      nlinarith [ht.1]

/-- 02.12. On any real horizon H, every recorded index n in a native
schedule is at most floor(H/pause). The positive pause is part of the schedule.
This proves the endpoint-inclusive count cap from actual native events rather
than from a separately supplied sequence of event times. -/
theorem native_event_index_cap {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (schedule : NativeSchedule guard score H pause)
    {n : ℕ} {t : ℝ} {i : Fin N} (he : (schedule.search n).event = some (t, i)) :
    n ≤ ⌊H / pause⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ schedule.positive_pause).mpr
  exact (native_event_time_lower schedule n t i he).trans
    ((schedule.search n).attained t i he).2.1

/-- 02.12. For a supplied native schedule on a finite candidate family and
any real horizon, the set of recorded slots is finite and contains at most
1 + floor(H/pause) elements. Empty candidate
families and deferral are allowed. Applied separately to IV and V this gives
the focus and action caps with pause rho and theta, respectively. -/
theorem native_schedule_finite_count {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (schedule : NativeSchedule guard score H pause) :
    Set.Finite {n | (schedule.search n).event ≠ none} ∧
      Set.ncard {n | (schedule.search n).event ≠ none} ≤ 1 + ⌊H / pause⌋₊ := by
  have hs : {n | (schedule.search n).event ≠ none} ⊆
      {n : ℕ | n < ⌊H / pause⌋₊ + 1} := by
    intro n hn
    cases he : (schedule.search n).event with
    | none => exact False.elim (hn he)
    | some p => exact Nat.lt_succ_of_le (native_event_index_cap schedule he)
  have hf : Set.Finite {n : ℕ | n < ⌊H / pause⌋₊ + 1} := Set.finite_Iio _
  refine ⟨hf.subset hs, ?_⟩
  have hcard := Set.ncard_le_ncard hs hf
  change _ ≤ (Set.Iio (⌊H / pause⌋₊ + 1)).ncard at hcard
  simpa [Nat.add_comm] using hcard

/-- 02.12, IV/V. Two schedules on the same finite family of guards, scores, horizon and pause
record exactly the same optional event in every slot. Their release values
after terminal deferral need not agree. The theorem proves uniqueness of the
entire timed record, including ties, from the native definitions alone. -/
theorem native_schedule_events_unique {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (left right : NativeSchedule guard score H pause) :
    ∀ n, (left.search n).event = (right.search n).event := by
  have compare {a b : ℝ} (he : a = b)
      (s : NativeSearch guard score a H) (s' : NativeSearch guard score b H) :
      s.event = s'.event := by
    subst b
    exact native_event_unique s s'
  intro n
  induction n with
  | zero =>
    have he : left.release 0 = right.release 0 :=
      left.initial_release.trans right.initial_release.symm
    exact compare he (left.search 0) (right.search 0)
  | succ n ih =>
    cases hl : (left.search n).event with
    | none =>
      have hr : (right.search n).event = none := ih.symm.trans hl
      rw [left.terminal n hl, right.terminal n hr]
    | some p =>
      have hr : (right.search n).event = some p := ih.symm.trans hl
      have he : left.release (n + 1) = right.release (n + 1) :=
        (left.next_release n p.1 p.2 hl).trans (right.next_release n p.1 p.2 hr).symm
      exact compare he (left.search (n + 1)) (right.search (n + 1))

/-- 02.12, IV/V: the schedule constructed from continuous guards and a positive pause. -/
def nativeScheduleOfPaths {N : ℕ} (guard score : ℝ → Fin N → ℝ)
    (H pause : ℝ) (hp : 0 < pause)
    (hc : ∀ i, ContinuousOn (fun t ↦ guard t i) (Set.Ici 0)) :
    NativeSchedule guard score H pause :=
  Classical.choice (native_schedule_exists guard score H pause hp hc)

/-- 02.12, IV: the pulse equals one precisely on the selected half-open focus windows. -/
def nativeFocusPulse {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (schedule : NativeSchedule guard score H pause) (t : ℝ) (i : Fin N) : ℝ :=
  if ∃ n s, (schedule.search n).event = some (s, i) ∧ s ≤ t ∧ t < s + pause
    then 1 else 0

/-- 02.12, IV/V. In any native schedule, two actual events with indices n<m
have times separated by at least its positive pause. The guards, scores and
real horizon are arbitrary; the schedule supplies attainment, terminal deferral
and the actual next-release rule. This is the refractory separation clause. -/
theorem native_event_separated {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (schedule : NativeSchedule guard score H pause)
    {n m : ℕ} {t u : ℝ} {i j : Fin N} (hnm : n < m)
    (hn : (schedule.search n).event = some (t, i))
    (hm : (schedule.search m).event = some (u, j)) : t + pause ≤ u := by
  induction m generalizing u j with
  | zero => omega
  | succ m ih =>
    cases he : (schedule.search m).event with
    | none => simp [schedule.terminal m he] at hm
    | some p =>
      have hu := ((schedule.search (m + 1)).attained u j hm).1
      rw [schedule.next_release m p.1 p.2 he] at hu
      by_cases hnm' : n = m
      · subst m
        have hp := Option.some.inj (hn.symm.trans he)
        cases hp
        exact hu
      · have hp := ih (by omega) he
        linarith [schedule.positive_pause]

/-- 02.12, IV. For two supplied native schedules on identical finite guards,
scores, horizon and pause, the half-open focus pulses agree at every real time
and label. No continuity or probability assumption beyond the native records is
added. Thus choosing a witness in nativeScheduleOfPaths does not choose a pulse. -/
theorem native_focus_pulse_unique {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (left right : NativeSchedule guard score H pause)
    (t : ℝ) (i : Fin N) : nativeFocusPulse left t i = nativeFocusPulse right t i := by
  simp only [nativeFocusPulse, native_schedule_events_unique left right]

end
end MindFormal
