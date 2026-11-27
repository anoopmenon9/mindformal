import MindFormal.Run.A908NativePairs.Calendar
import MindFormal.Run.NativeHistory
set_option linter.style.header false
set_option linter.style.longLine false

/-! Native calendars when some candidate always qualifies: the k-th search
fires exactly at its release k·pause (within the horizon), whatever wins it,
and a label that strictly out-scores every other qualified candidate at a
release is the label recorded there. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set

variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}

/-- A search whose release is qualified fires at its release. -/
theorem search_at_release {release : ℝ} (S : NativeSearch guard score release H)
    (hR : release ≤ H) (w : Fin N) (hq : 0 ≤ guard release w) :
    ∃ i, S.event = some (release, i) := by
  cases he : S.event with
  | none => exact False.elim ((not_lt_of_ge hq) (S.deferred he release ⟨le_rfl, hR⟩ w))
  | some e =>
    rcases e with ⟨t, j⟩
    obtain ⟨hrt, -, -⟩ := S.attained t j he
    have ht : t = release := by
      by_contra hne
      have hlt : release < t := lt_of_le_of_ne hrt (Ne.symm hne)
      exact (not_lt_of_ge hq) (S.earliest t j he release le_rfl hlt w)
    exact ⟨j, by rw [ht]⟩

/-- A strictly dominant qualified label at the event time is the recorded label. -/
theorem search_label {release : ℝ} (S : NativeSearch guard score release H) {t : ℝ} {i w : Fin N}
    (he : S.event = some (t, i)) (hq : 0 ≤ guard t w)
    (hd : ∀ j, j ≠ w → 0 ≤ guard t j → score t j < score t w) : i = w := by
  by_contra hne
  have hi := (S.attained t i he).2.2
  exact (not_lt_of_ge (S.maximal t i he w hq)) (hd i hne hi)

/-- If at every time some label qualifies, the k-th search fires at k·pause. -/
theorem always_calendar (S : NativeSchedule guard score H pause)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∃ w, 0 ≤ guard t w) :
    ∀ k : ℕ, (k : ℝ) * pause ≤ H → ∃ i, (S.search k).event = some ((k : ℝ) * pause, i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (0 : ℝ) ≤ H := by simpa using hk
    obtain ⟨w, hw⟩ := hq 0 ⟨le_rfl, h0⟩
    have hr := S.initial_release
    obtain ⟨i, hi⟩ := search_at_release (S.search 0) (by rw [hr]; exact h0) w (by rw [hr]; exact hw)
    exact ⟨i, by rw [hi, hr]; simp⟩
  | succ k ih =>
    intro hk
    have hp := S.positive_pause
    have hk' : (k : ℝ) * pause ≤ H := by push_cast at hk; nlinarith
    obtain ⟨i, hi⟩ := ih hk'
    have hrel := S.next_release k _ i hi
    have hrel' : S.release (k + 1) = ((k + 1 : ℕ) : ℝ) * pause := by rw [hrel]; push_cast; ring
    have hU : 0 ≤ ((k + 1 : ℕ) : ℝ) * pause := mul_nonneg (Nat.cast_nonneg _) hp.le
    obtain ⟨w, hw⟩ := hq _ ⟨hU, hk⟩
    obtain ⟨j, hj⟩ := search_at_release (S.search (k + 1)) (by rw [hrel']; exact hk) w
      (by rw [hrel']; exact hw)
    exact ⟨j, by rw [hj, hrel']⟩

/-- Under the same hypothesis, the k-th recorded label is the strictly dominant one. -/
theorem always_calendar_label (S : NativeSchedule guard score H pause)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∃ w, 0 ≤ guard t w) (k : ℕ) (hk : (k : ℝ) * pause ≤ H)
    (w : Fin N) (hw : 0 ≤ guard ((k : ℝ) * pause) w)
    (hd : ∀ j, j ≠ w → 0 ≤ guard ((k : ℝ) * pause) j →
      score ((k : ℝ) * pause) j < score ((k : ℝ) * pause) w) :
    (S.search k).event = some ((k : ℝ) * pause, w) := by
  obtain ⟨i, hi⟩ := always_calendar S hq k hk
  have := search_label (S.search k) hi hw hd
  rw [hi, this]

/-- Beyond the horizon no search fires. -/
theorem calendar_none (S : NativeSchedule guard score H pause) (k : ℕ)
    (hk : H < (k : ℝ) * pause) : (S.search k).event = none := by
  cases he : (S.search k).event with
  | none => rfl
  | some p =>
    have hl := native_event_time_lower S k p.1 p.2 he
    have hH := (S.search k).attained p.1 p.2 he
    exact absurd (hH.2.1) (not_le.mpr (lt_of_lt_of_le hk hl))

end
end MindFormal.A910SearchReturns
