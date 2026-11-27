import MindFormal.Run.ResidualSearchShift

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set

/-- Any post-cut native act has a first post-cut predecessor in the same
clock. This is extracted from the closed prefix, including timeout cases. -/
theorem first_query_event {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a : ℝ}
    (S : NativeSchedule g f H p) (haH : a ≤ H) (hquiet : ∀ i, g a i < 0)
    {j : ℕ} {t : ℝ} {i : Fin N} (he : (S.search j).event = some (t, i)) (hat : a < t) :
    ∃ k u c, u ∈ Ioc a t ∧ (S.search k).event = some (u, c) ∧
      ∀ m s b, (S.search m).event = some (s, b) → a ≤ s → u ≤ s := by
  let k := RetainedClock.nextIndex (nativeActionHistory (S.closedPrefix a haH))
  have hkj : k ≤ j := RetainedClock.future_index S a haH he hat
  cases hk : (S.search k).event with
  | none =>
    have hh := native_terminal_after S k j hkj hk
    rw [he] at hh
    contradiction
  | some v =>
    have hav : a < v.1 := RetainedClock.future_strict S a haH 0
      (by simpa only [Nat.add_zero] using hk)
    have hvt : v.1 ≤ t := by
      rcases hkj.eq_or_lt with heq | hlt
      · subst j
        have hh := congrArg Prod.fst (Option.some.inj (hk.symm.trans he))
        exact hh.le
      · have hh := native_event_separated S hlt hk he
        linarith [S.positive_pause]
    refine ⟨k, v.1, v.2, ⟨hav, hvt⟩, hk, ?_⟩
    intro m s b hm has
    have has' : a < s := lt_of_le_of_ne has (by
      intro hsame
      have hg := ((S.search m).attained _ _ hm).2.2
      rw [ ← hsame] at hg
      exact (not_lt_of_ge hg) (hquiet b))
    have hkm := RetainedClock.future_index S a haH hm has'
    rcases hkm.eq_or_lt with heq | hlt
    · subst m
      have hh := congrArg Prod.fst (Option.some.inj (hk.symm.trans hm))
      exact hh.le
    · have hh := native_event_separated S hlt hk hm
      linarith [S.positive_pause]

end
end MindFormal.A617PaperConsumers
