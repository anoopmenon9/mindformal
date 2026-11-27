import MindFormal.Run.A881AcquiredRoutes.NativeReadClock
set_option linter.style.header false

/-! No focus pulse precedes the actual first focus. This follows from
the constructed native schedule, including its terminal and refractory
rules, and does not prescribe a winner or a first-focus time. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

theorem native_pulse_before_first {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause cut t : ℝ} (S : NativeSchedule guard score H pause)
    (hfirst : ∀ u i, (S.search 0).event = some (u, i) → cut ≤ u)
    (ht : t < cut) (i : Fin N) : nativeFocusPulse S t i = 0 := by
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨k, u, he, hut, _⟩
  cases he0 : (S.search 0).event with
  | none =>
    have hh := native_terminal_after S 0 k (Nat.zero_le k) he0
    rw [hh] at he
    cases he
  | some p =>
    have hcut := hfirst p.1 p.2 he0
    have hpu : p.1 ≤ u := by
      by_cases hk : k = 0
      · subst k
        exact le_of_eq (congrArg Prod.fst (Option.some.inj (he0.symm.trans he)))
      · have hh := native_event_separated S (Nat.pos_of_ne_zero hk) he0 he
        linarith [S.positive_pause]
    linarith

theorem global_pulse_before_first {N n : ℕ} {T : Type*} [Fintype T]
    (G : PhysicalGlobalData N n T Unit) {H cut t : ℝ}
    (hfirst : ∀ u i, ((G.native H true).search 0).event = some (u, i) → cut ≤ u)
    (ht : t ∈ Icc 0 H) (hcut : t < cut) (i : Fin N) : G.pulse t i = 0 := by
  rw [physicalGlobal_native_focus_field G H t ht i]
  exact native_pulse_before_first (G.native H true) hfirst hcut i

end
end MindFormal.A881AcquiredRoutes
