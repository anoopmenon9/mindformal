import MindFormal.Example.A695LearningValue.SpacingRead
import MindFormal.Example.A695LearningValue.LearningRecallPaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission
open scoped NNReal

/-- The moving window is exactly the complete native probe while its
endpoints lie inside the chosen construction horizon. -/
theorem spacingRead_native {Ω : Type*} [MeasurableSpace Ω] (P : Parameters)
    (p d g : ℝ) (s : Sources 2 → ℝ) (hs : ∀ j, 0 < s j)
    (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B) (H L : ℝ≥0)
    (hc : 0 ≤ 2 * p + g + d) (hH : 2 * p + g + d + L ≤ H) (z : Ω) :
    spacingRead P p d H L g (mixedCompactPath P (spacingDisplay p d g) s hs B hB H z)=
      nativeRecallMaximum P (spacingDisplay p d g) s hs B hB H L (2*p+g+d) z := by
  change pathMaximum (P.m⁻¹ • activityWindow H L 1 (2*p+g+d)
    (nativeCompactPath
      ((mixedExperiment P (spacingDisplay p d g) s hs B hB H).supportHistory z) H)) = _
  rw [activityWindow_native _ _ L 1 hc hH]
  rfl

end
end MindFormal.A695LearningValue.LearningLeading
