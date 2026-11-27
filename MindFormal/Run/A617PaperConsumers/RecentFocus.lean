import MindFormal.Run.A617PaperConsumers.FormationFocus

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem actual_focus_recent_excluded {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (P : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N)
    (hquiet : ∀ s ∈ Icc (max 0 (t - P.pause true)) t, P.x s i < P.reads.awarenessBar) :
    P.pulse t i = 0 := by
  rw [physicalGlobal_native_focus_field P H t ht i]
  unfold nativeFocusPulse
  split_ifs with h
  · obtain ⟨k, s, he, hs, hts⟩ := h
    have ha := ((P.native H true).search k).attained s i he
    have hs0 : 0 ≤ s :=
      (mul_nonneg (Nat.cast_nonneg k) (P.native H true).positive_pause.le).trans
        (native_event_time_lower (P.native H true) k s i he)
    have hg := ha.2.2
    change 0 ≤ min (P.x s i - P.reads.awarenessBar) _ at hg
    have haware := hg.trans (min_le_left _ _)
    have hlow : max 0 (t - P.pause true) ≤ s := max_le hs0 (by linarith only [hts])
    linarith only [haware, hquiet s ⟨hlow, hs⟩]
  · rfl

end
end MindFormal.A617PaperConsumers
