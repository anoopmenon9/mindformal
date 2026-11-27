import MindFormal.Run.NativeHistory
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
open Set

/-- Native chronology identifies every slot before an attained act. -/
theorem NativeSchedule.before_index {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule g f H pause) {K j : ℕ} {D t : ℝ}
    {finish i : Fin N} (hfinish : (S.search K).event=some (D,finish))
    (he : (S.search j).event=some (t,i)) (ht : t < D) : j < K := by
  by_contra hn
  have hKj : K ≤ j := Nat.le_of_not_gt hn
  by_cases hj : K=j
  · subst j
    have hh := congrArg Prod.fst (Option.some.inj (hfinish.symm.trans he))
    linarith
  · have hh := native_event_separated S (lt_of_le_of_ne hKj hj) hfinish he
    linarith [S.positive_pause]

/-- A pending-slot timeout excludes every later slot as well. Earlier
slots are checked separately, so an endpoint test cannot hide an endorsement. -/
theorem NativeSchedule.prefix_timeout {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule g f H pause) (K : ℕ) (D : ℝ)
    (bad : Set (Fin N))
    (hprefix : ∀ j < K,∀ t i,(S.search j).event=some (t,i) → i ∉ bad)
    (htail : ∀ t i,(S.search K).event=some (t,i) → D < t) :
    ∀ j t i,(S.search j).event=some (t,i) → t ≤ D → i ∉ bad := by
  intro j t i he ht
  by_cases hj : j < K
  · exact hprefix j hj t i he
  · have hKj : K ≤ j := Nat.le_of_not_gt hj
    cases hK : (S.search K).event with
    | none =>
      have hh := native_terminal_after S K j hKj hK
      rw [hh] at he
      contradiction
    | some q =>
      have hD := htail q.1 q.2 hK
      by_cases hEq : K=j
      · subst j
        have hh := Option.some.inj (hK.symm.trans he)
        have htime := congrArg Prod.fst hh
        linarith
      · have hh := native_event_separated S (lt_of_le_of_ne hKj hEq) hK he
        linarith [S.positive_pause]

/-- An attained finish with no missing-card selection in its prefix is
strictly earlier than every missing-card selection in the whole native history. -/
theorem NativeSchedule.finish_before_missing {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule g f H pause) (K : ℕ) (D : ℝ)
    (finish missing : Fin N) (hfinish : (S.search K).event=some (D,finish))
    (hne : finish ≠ missing)
    (hprefix : ∀ j < K,∀ t i,(S.search j).event=some (t,i) → i ≠ missing) :
    ∀ j t,(S.search j).event=some (t,missing) → D < t := by
  intro j t he
  by_cases hj : j < K
  · exact False.elim (hprefix j hj t missing he rfl)
  · by_cases hEq : j=K
    · subst j
      have hh := congrArg Prod.snd (Option.some.inj (hfinish.symm.trans he))
      exact False.elim (hne hh)
    · have hh := native_event_separated S (by omega : K < j) hfinish he
      linarith [S.positive_pause]

end MindFormal
