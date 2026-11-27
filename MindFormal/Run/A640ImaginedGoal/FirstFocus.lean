import MindFormal.Run.A640ImaginedGoal.Native
import MindFormal.Run.A640ImaginedGoal.Stops
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

theorem native_pulse_before_time {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g v H ρ) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < eventTime ((nativeActionHistory S).val 0)) :
    nativeFocusPulse S t = 0 := by
  cases he : (S.search 0).event with
  | none =>
    have hn : ∀ j, (S.search j).event = none :=
      fun j ↦ native_terminal_after S 0 j (Nat.zero_le j) he
    funext i
    have hne : ¬∃ j a, (S.search j).event = some (a, i) ∧ a ≤ (t : ℝ) ∧ (t : ℝ) < a + ρ := by
      rintro ⟨j, a, hj, _⟩
      rw [hn j] at hj
      contradiction
    simp [nativeFocusPulse, hne]
  | some p =>
    rcases p with ⟨a, i⟩
    have ha : 0 ≤ a := by simpa using native_event_time_lower S 0 a i he
    have hv : (nativeActionHistory S).val 0 = (a, Sum.inl i) := by
      simp only [nativeActionHistory, he]
    rw [hv, eventTime, ite_eq_left (by simp [SlotFull])] at ht
    have hta : (t : ℝ) < a := by
      have htc : (t : ℝ) < (a.toNNReal : ℝ) := by
        exact_mod_cast WithTop.coe_lt_coe.mp ht
      rw [Real.toNNReal_of_nonneg ha] at htc
      exact htc
    exact native_pulse_before_first S he hta

theorem record_pulse_before {Ω : Type*} {N n : ℕ} {V Λ : Type*}
    (reads : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < focusStop reads pause hp hX H ω) :
    historyPulse (pause true) (procRecord reads pause hp hX H ω true) t = 0 := by
  change historyPulse (pause true)
    (nativeActionHistory (pathSchedule reads pause hp H.coe_nonneg (processPath hX H ω) true)) t = _
  rw [historyPulse_native]
  exact native_pulse_before_time _ t ht

end
end MindFormal.A640ImaginedGoal
