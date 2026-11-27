import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A late qualified time forces a late event of this very schedule. The
guard may include an arbitrary entering residual release. -/
theorem schedule_qualified_after {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g v H ρ) (a t : ℝ) (ha : 0 ≤ a) (ht : a + ρ ≤ t)
    (hH : t ≤ H) (i : Fin N) (hq : 0 ≤ g t i) :
    ∃ j u k, a ≤ u ∧ (S.search j).event = some (u, k) := by
  by_contra hn
  have hb : ∀ j, ∃ u k, (S.search j).event = some (u, k) ∧ u < a := by
    intro j
    induction j with
    | zero =>
      obtain ⟨u, k, he, _⟩ := native_qualified_by (S.search 0)
        ⟨by rw [S.initial_release]; linarith [S.positive_pause], hH⟩ i hq
      exact ⟨u, k, he, lt_of_not_ge fun h ↦ hn ⟨0, u, k, h, he⟩⟩
    | succ j ih =>
      obtain ⟨u, k, he, hu⟩ := ih
      have hrel := S.next_release j u k he
      have hp : S.release (j + 1) ≤ t := by rw [hrel]; linarith
      obtain ⟨v, k', hv, _⟩ := native_qualified_by (S.search (j + 1)) ⟨hp, hH⟩ i hq
      exact ⟨v, k', hv, lt_of_not_ge fun h ↦ hn ⟨j + 1, v, k', h, hv⟩⟩
  obtain ⟨u, k, he, _⟩ := hb (⌊H / ρ⌋₊ + 1)
  have hc := native_event_index_cap S he
  omega

end
end MindFormal.A617Settling
