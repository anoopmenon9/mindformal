import MindFormal.Run.NativeLocality
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- If a content qualifies throughout an interval at least one pause long,
the original native schedule has an event in that interval. The release is
derived from prior events, including when a focus was already active at entry. -/
theorem native_event_in_window {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause L U : ℝ} (S : NativeSchedule g f H pause)
    (hL : 0 ≤ L) (hspan : L + pause ≤ U) (hU : U ≤ H)
    (w : Fin N) (hq : ∀ t ∈ Icc L U, 0 ≤ g t w) :
    ∃ k t i, t ∈ Icc L U ∧ (S.search k).event = some (t, i) := by
  by_contra hn
  have hp := S.positive_pause
  have hbefore : ∀ k, ∃ t i, (S.search k).event = some (t, i) ∧ t < L := by
    intro k
    induction k with
    | zero =>
      obtain ⟨t, i, he, ht⟩ := native_qualified_by (S.search 0)
        ⟨by rw [S.initial_release]; exact hL, by linarith⟩ w
        (hq L ⟨le_rfl, by linarith⟩)
      refine ⟨t, i, he, lt_of_not_ge fun hLt ↦ ?_⟩
      exact hn ⟨0, t, i, ⟨hLt, by linarith⟩, he⟩
    | succ k ih =>
      obtain ⟨t, i, he, ht⟩ := ih
      have hr := S.next_release k t i he
      have hqtime : max L (S.release (k + 1)) ∈ Icc L U := by
        rw [hr]
        exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
      obtain ⟨u, j, hu, hut⟩ := native_qualified_by (S.search (k + 1))
        ⟨le_max_right _ _, hqtime.2.trans hU⟩ w (hq _ hqtime)
      refine ⟨u, j, hu, lt_of_not_ge fun hLu ↦ ?_⟩
      exact hn ⟨k + 1, u, j, ⟨hLu, hut.trans hqtime.2⟩, hu⟩
  obtain ⟨t, i, he, _⟩ := hbefore (⌊H / pause⌋₊ + 1)
  have hcap := native_event_index_cap S he
  omega

/-- At a qualified release the native actor is one of the qualified set,
even when several correct labels compete. Fixed native priority is retained. -/
theorem native_release_in_set {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H : ℝ}
    (S : NativeSearch g f r H) (C : Set (Fin N)) (hr : r ≤ H)
    (hqual : ∃ i ∈ C, 0 ≤ g r i) (hwrong : ∀ i, i ∉ C → g r i < 0) :
    ∃ i ∈ C, S.event = some (r, i) := by
  obtain ⟨w, _, hw⟩ := hqual
  obtain ⟨t, i, he, ht⟩ := native_qualified_by S ⟨le_rfl, hr⟩ w hw
  have ha := S.attained t i he
  have ht' : t = r := le_antisymm ht ha.1
  subst t
  exact ⟨i, by by_contra hn; exact (not_lt_of_ge ha.2.2) (hwrong i hn), he⟩

end
end MindFormal
