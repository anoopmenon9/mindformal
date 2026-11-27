import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: native first-event and short-window consequences of proved
guards and scores. Fixed priority, all qualified rivals and release/expiry
times are retained. These are pathwise tools, not probability premises. -/
namespace MindFormal
noncomputable section
open Set

/-- A qualifying largest score at release, first among its score ties,
is the actual recorded event. Every eligible rival is quantified. -/
theorem native_search_at_release {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch guard score r H) (j : Fin N) (hr : r ≤ H)
    (hg : 0 ≤ guard r j)
    (hs : ∀ i, 0 ≤ guard r i → score r i ≤ score r j)
    (hp : ∀ i, 0 ≤ guard r i → score r i = score r j → j ≤ i) :
    S.event = some (r,j) := by
  cases he : S.event with
  | none => exact False.elim ((not_le.mpr (S.deferred he r ⟨le_rfl,hr⟩ j)) hg)
  | some p =>
    rcases p with ⟨t,i⟩
    have ha := S.attained t i he
    have ht : t = r := by
      apply le_antisymm _ ha.1
      by_contra hh
      exact (not_le.mpr (S.earliest t i he r le_rfl (lt_of_not_ge hh) j)) hg
    subst t
    have hscore : score r i = score r j := le_antisymm (hs i ha.2.2) (S.maximal r i he j hg)
    have hi : i = j := le_antisymm (S.priority r i he j hg hscore.symm) (hp i ha.2.2 hscore)
    subst i
    rfl

/-- When the horizon precedes the first pulse's expiry, every later
search is deferred; its release cannot precede the actual refractory gap. -/
theorem native_short_records {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (j : Fin N)
    (hfirst : (S.search 0).event = some (0,j)) (hH : H < pause) :
    S.release 1 = pause ∧ ∀ m : ℕ, 0 < m → (S.search m).event = none := by
  constructor
  · simpa only [zero_add] using S.next_release 0 0 j hfirst
  · intro m hm
    cases he : (S.search m).event with
    | none => rfl
    | some p =>
      have ht := (S.search m).attained p.1 p.2 he
      have hs := native_event_separated S hm hfirst he
      linarith

/-- The half-open pulse is derived from the actual first record and
pause, including the time-zero endpoint. The deadline is below expiry. -/
theorem native_short_pulse {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (j : Fin N)
    (hfirst : (S.search 0).event = some (0,j)) (hH : H < pause)
    (t : ℝ) (ht : t ∈ Icc 0 H) : nativeFocusPulse S t = heldMode (some j) := by
  apply native_schedule_held_pulse S j (m := 1) _ ht.1
  · norm_num
    exact ht.2.trans_lt hH
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa only [Nat.cast_zero,zero_mul] using hfirst

end
end MindFormal
