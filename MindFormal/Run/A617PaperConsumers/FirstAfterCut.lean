import MindFormal.Run.A617PaperConsumers.FirstAction
import MindFormal.Run.ResidualSearchShift

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set

/-- A quiet query cut derives the pending index and its retained release
from the original clock. Branch estimates still concern the original run. -/
theorem first_action_after_cut {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a d : ℝ}
    (S : NativeSchedule g f H p) (ha : 0 ≤ a) (had : a + p ≤ d) (hdH : d ≤ H)
    (hquiet : ∀ i, g a i < 0) (right : Fin N)
    (hread : ∀ t ∈ Icc a d,
      (∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s) →
      (∀ i, i ≠ right → g t i < 0) ∧ (t = d → 0 ≤ g t right)) :
    ∃ k t, t ∈ Ioc a d ∧ (S.search k).event = some (t, right) ∧
      ∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s := by
  have had' : a ≤ d := by linarith [S.positive_pause]
  have haH := had'.trans hdH
  let P := S.closedPrefix a haH
  let k := RetainedClock.nextIndex (nativeActionHistory P)
  have hbefore j (hj : j < k) : ∃ t i, (S.search j).event = some (t, i) ∧ t < a := by
    have hm := RetainedClock.nextIndex_minimal (nativeActionHistory P) hj
    cases he : (P.search j).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hm
    | some v =>
      have hh := (RetainedClock.closed_event S a haH j v.1 v.2).mp he
      refine ⟨v.1, v.2, hh.1, lt_of_le_of_ne hh.2 ?_⟩
      intro heq
      have hg := ((S.search j).attained _ _ hh.1).2.2
      rw [heq] at hg
      exact (not_lt_of_ge hg) (hquiet v.2)
  have hafter t i (he : (S.search k).event = some (t, i)) : a < t := by
    exact RetainedClock.future_strict S a haH 0 (by simpa only [Nat.add_zero] using he)
  have hr : S.release k ≤ d := by
    by_cases hk : k = 0
    · rw [hk, S.initial_release]
      exact ha.trans had'
    · obtain ⟨t, i, he⟩ := RetainedClock.native_last_exists P hk
      have hh := (RetainedClock.closed_event S a haH (k - 1) t i).mp he
      have hr := S.next_release (k - 1) t i hh.1
      rw [show k - 1 + 1 = k by omega] at hr
      rw [hr]
      linarith [hh.2]
  obtain ⟨t, ht, he, hfirst⟩ := first_action_from_cut S k had' hdH hr hbefore
    (fun t i he ↦ (hafter t i he).le) right hread
  exact ⟨k, t, ⟨hafter t right he, ht.2⟩, he, hfirst⟩

end
end MindFormal.A617PaperConsumers
