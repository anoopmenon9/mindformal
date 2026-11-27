import MindFormal.Tools.A695LearningValue.SourceWindowIndependence
import MindFormal.Tools.A695LearningValue.CompletedMeasurable

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The compact version of a past window is measurable at its right
endpoint on the completed original filtration. -/
theorem sourceWindow_past_measurable (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A=0 → MeasurableSet[ℱ 0] A) (s H : ℝ≥0) :
    Measurable[ℱ (s+H)] (sourceWindow hB s H) := by
  have heval (j : J) (t : Icc (0 : ℝ≥0) H) :
      Measurable[ℱ (s+H)] (fun ω ↦ sourceWindow hB s H ω j t) := by
    apply measurable_of_null_complete (mΩ := mΩ) μ (ℱ (s+H))
      (fun A hA ↦ (ℱ.mono bot_le) A (hnull A hA))
      ((hB.measurable_le j (add_le_add le_rfl t.property.2)).sub
        (hB.measurable_le j (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ H from bot_le))))
    filter_upwards [sourceWindow_original hB s H] with ω hω
    exact hω j t
  let : MeasurableSpace Ω := ℱ (s+H)
  exact Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr (heval j)

/-- Adjacent source windows are independent on the original ground.
This includes all coordinates of both compact windows. -/
theorem sourceWindow_adjacent_independent (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A=0 → MeasurableSet[ℱ 0] A) (s H L : ℝ≥0) :
    IndepFun (sourceWindow hB s H) (sourceWindow hB (s+H) L) μ :=
  sourceWindow_independent hB (s+H) L (sourceWindow_past_measurable hB hnull s H)

end
end MindFormal.A695LearningValue
