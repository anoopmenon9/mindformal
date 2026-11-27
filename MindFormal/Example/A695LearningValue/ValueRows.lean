import MindFormal.Example.A695LearningValue.ValuePrimitives

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem activity_amplitude (a : Fin 2) (epsilon : ℝ)
    (z : InstanceArguments 4 2 Unit Unit) (i : Fin 4) (j : GroupSources) :
    (mind a epsilon).amplitude z (.inr (.inl i)) j =
      if j = (a, .inr (.inl i)) then epsilon else 0 := by
  rcases j with ⟨arm, src⟩
  by_cases ha : arm = a <;> by_cases hs : src = .inr (.inl i) <;>
    simp [mind, A595Carried.Source.withGain, ValueFamily.withDrive, RationalMind.toInstance,
      groupData, data, A630GameLearning.Source.data, A630GameLearning.Source.originalSource, ha, hs]

theorem value_amplitude (a : Fin 2) (epsilon : ℝ)
    (z : InstanceArguments 4 2 Unit Unit) (i : Fin 4) (b : Fin 2) (j : GroupSources) :
    (mind a epsilon).amplitude z (.inr (.inr (.inl (i, b, ())))) j =
      if j = (a, .inr (.inr (i, b))) then epsilon else 0 := by
  rcases j with ⟨arm, src⟩
  by_cases ha : arm = a <;> by_cases hs : src = .inr (.inr (i, b)) <;>
    simp [mind, A595Carried.Source.withGain, ValueFamily.withDrive, RationalMind.toInstance,
      groupData, data, A630GameLearning.Source.data, A630GameLearning.Source.originalSource, ha, hs]

theorem activity_row (a : Fin 2) {epsilon : ℝ} (he : 0 ≤ epsilon)
    (z : InstanceArguments 4 2 Unit Unit) (i : Fin 4) :
    (∑' j, ‖(mind a epsilon).amplitude z (.inr (.inl i)) j‖ₑ ^ 2) = ENNReal.ofReal (epsilon ^ 2) := by
  simp_rw [activity_amplitude, apply_ite (fun x : ℝ ↦ ‖x‖ₑ ^ 2)]
  simp [Real.enorm_of_nonneg he, ← ENNReal.ofReal_pow he]

theorem value_row (a : Fin 2) {epsilon : ℝ} (he : 0 ≤ epsilon)
    (z : InstanceArguments 4 2 Unit Unit) (i : Fin 4) (b : Fin 2) :
    (∑' j, ‖(mind a epsilon).amplitude z (.inr (.inr (.inl (i, b, ())))) j‖ₑ ^ 2) =
      ENNReal.ofReal (epsilon ^ 2) := by
  simp_rw [value_amplitude, apply_ite (fun x : ℝ ↦ ‖x‖ₑ ^ 2)]
  simp [Real.enorm_of_nonneg he, ← ENNReal.ofReal_pow he]

end
end MindFormal.A695LearningValue.ValueDelay
