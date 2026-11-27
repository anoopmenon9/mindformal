import MindFormal.Run.NativePrefixExclusion
import MindFormal.Run.RestartedActivity

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set

/-- The first search at a query cut retains its real release. Estimates are
only required on the branch with no earlier query event. No blank, prescribed
winner, fresh clock, or prescribed event time is introduced. -/
theorem first_action_from_cut {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a d : ℝ}
    (S : NativeSchedule g f H p) (n : ℕ) (had : a ≤ d) (hdH : d ≤ H)
    (hrelease : S.release n ≤ d)
    (hbefore : ∀ m < n, ∃ t i, (S.search m).event = some (t, i) ∧ t < a)
    (hafter : ∀ t i, (S.search n).event = some (t, i) → a ≤ t)
    (right : Fin N)
    (hread : ∀ t ∈ Icc a d,
      (∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s) →
      (∀ i, i ≠ right → g t i < 0) ∧ (t = d → 0 ≤ g t right)) :
    ∃ t, t ∈ Icc a d ∧ (S.search n).event = some (t, right) ∧
      ∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s := by
  have hprefix {t : ℝ}
      (hslot : ∀ s i, (S.search n).event = some (s, i) → t ≤ s) :
      ∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s := by
    intro m s i hit has
    rcases lt_trichotomy m n with hm | rfl | hm
    · obtain ⟨u, j, he, hua⟩ := hbefore m hm
      have heq := Option.some.inj (hit.symm.trans he)
      cases heq
      linarith
    · exact hslot s i hit
    · have hn : ∃ u j, (S.search n).event = some (u, j) := by
        cases he : (S.search n).event with
        | some v => exact ⟨v.1, v.2, rfl⟩
        | none =>
          have hnone : ∀ k, n ≤ k → (S.search k).event = none := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => exact he
            | succ k _ ih => exact S.terminal k ih
          simp [hnone m hm.le] at hit
      obtain ⟨u, j, he⟩ := hn
      have hs := native_event_separated S hm he hit
      linarith [hslot u j he, S.positive_pause]
  have exists_by : ∃ t i, (S.search n).event = some (t, i) ∧ t ≤ d := by
    by_contra h
    have hdslot : ∀ s i, (S.search n).event = some (s, i) → d ≤ s := by
      intro s i he
      by_contra hs
      exact h ⟨s, i, he, (lt_of_not_ge hs).le⟩
    have hq := (hread d ⟨had, le_rfl⟩ (hprefix hdslot)).2 rfl
    obtain ⟨t, i, he, htd⟩ := native_qualified_by (S.search n)
      ⟨hrelease, hdH⟩ right hq
    exact h ⟨t, i, he, htd⟩
  obtain ⟨t, i, he, htd⟩ := exists_by
  have hat := hafter t i he
  have hp := hprefix (fun s j hs ↦ by
    have heq := Option.some.inj (he.symm.trans hs)
    cases heq
    exact le_rfl)
  have hi : i = right := by
    by_contra hn
    exact (not_lt_of_ge ((S.search n).attained t i he).2.2)
      ((hread t ⟨hat, htd⟩ hp).1 i hn)
  subst i
  exact ⟨t, ⟨hat, htd⟩, he, hp⟩

end
end MindFormal.A617PaperConsumers
