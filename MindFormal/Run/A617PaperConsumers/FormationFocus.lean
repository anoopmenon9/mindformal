import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Run.ActualWriting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem native_focus_pair_le {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g f H p) (t : ℝ) (i j : Fin N) (hij : i ≠ j) :
    nativeFocusPulse S t i + nativeFocusPulse S t j ≤ 1 := by
  unfold nativeFocusPulse
  split_ifs with hi hj
  · obtain ⟨a, s, ha, has, hta⟩ := hi
    obtain ⟨b, u, hb, hbu, htb⟩ := hj
    rcases lt_trichotomy a b with hab | hab | hab
    · have hh := native_event_separated S hab ha hb
      linarith
    · subst b
      have he := Option.some.inj (ha.symm.trans hb)
      exact (hij (congrArg Prod.snd he)).elim
    · have hh := native_event_separated S hab hb ha
      linarith
  all_goals norm_num

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem actual_focus_pair_le (G : PhysicalGlobalData N n T Λ)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin N) (hij : i ≠ j) :
    G.pulse t i + G.pulse t j ≤ 1 := by
  rw [physicalGlobal_native_focus_field G t t ⟨ht, le_rfl⟩ i,
    physicalGlobal_native_focus_field G t t ⟨ht, le_rfl⟩ j]
  exact native_focus_pair_le _ t i j hij

/-- Awareness excludes an outside pulse on a whole actual prefix; a
native selection always witnesses an earlier guard qualification. -/
theorem actual_focus_excluded (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (outside : Fin N → Prop)
    (hquiet : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, outside i → G.x s i < G.reads.awarenessBar)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) (hi : outside i) :
    G.pulse t i = 0 := by
  rw [physicalGlobal_native_focus_field G H t ht i]
  unfold nativeFocusPulse
  split_ifs with h
  · obtain ⟨k, s, he, hs, _⟩ := h
    have ha := ((G.native H true).search k).attained s i he
    have hs0 : 0 ≤ s :=
      (mul_nonneg (Nat.cast_nonneg k) (G.native H true).positive_pause.le).trans
        (native_event_time_lower (G.native H true) k s i he)
    have hguard := ha.2.2
    change 0 ≤ min (G.x s i - G.reads.awarenessBar) _ at hguard
    have haware := le_trans hguard (min_le_left _ _)
    linarith [hquiet s ⟨hs0, hs.trans ht.2⟩ i hi]
  · rfl

end
end MindFormal.A617PaperConsumers
