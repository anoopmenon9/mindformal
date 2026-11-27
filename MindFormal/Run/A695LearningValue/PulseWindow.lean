import MindFormal.Run.A695LearningValue.NativePulseBudget

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
attribute [local instance] Classical.propDecidable

theorem native_pulse_at_event {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H p : ℝ} (S : NativeSchedule guard score H p) {m : ℕ} {u t : ℝ}
    {w : Fin N} (he : (S.search m).event = some (u, w)) (hu : u ≤ t) (ht : t < u + p)
    (i : Fin N) : nativeFocusPulse S t i=if i=w then 1 else 0 := by
  have hw : nativeFocusPulse S t w=1 := by
    unfold nativeFocusPulse
    exact ite_eq_left ⟨m,u,he,hu,ht⟩
  by_cases hi : i=w
  · rw [ite_eq_left hi,hi,hw]
  rw [ite_eq_right hi]
  unfold nativeFocusPulse
  apply ite_eq_right
  intro hz
  have hh : nativeFocusPulse S t i=1 := by
    unfold nativeFocusPulse
    exact ite_eq_left hz
  exact hi (native_pulse_unique S hh hw)

end
end MindFormal.A695LearningValue
