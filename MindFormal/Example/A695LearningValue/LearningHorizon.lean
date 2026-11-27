import MindFormal.Example.A695LearningValue.LearningInputPrice
import MindFormal.Example.A695LearningValue.LearningRecallPaths
import MindFormal.Run.A695LearningValue.ActivityWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B)

/-- Changing the construction horizon preserves every shorter native
physical path, by binding both paths to the same finite original sources. -/
theorem mixed_horizon (H K : ℝ≥0) (hHK : H ≤ K) : ∀ᵐ z ∂B.μ,
    nativeCompactPath ((mixedExperiment P D s hs B hB H).supportHistory z) H =
      nativeCompactPath ((mixedExperiment P D s hs B hB K).supportHistory z) H := by
  filter_upwards [mixed_path_binding P D s hs B hB H H le_rfl,
    mixed_path_binding P D s hs B hB K H hHK] with z hH hK
  exact hH.trans hK.symm

/-- Probe windows lying inside the common prefix have the same native
read even when the construction used a longer finite total horizon. -/
theorem nativeRecall_horizon (D : Display 2) (s : Sources 2 → ℝ)
    (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H K L : ℝ≥0) (hHK : H ≤ K)
    {cut : ℝ} (hc : 0 ≤ cut) (hL : cut + L ≤ H) : ∀ᵐ z ∂B.μ,
    nativeRecallMaximum P D s hs B hB H L cut z =
      nativeRecallMaximum P D s hs B hB K L cut z := by
  filter_upwards [mixed_horizon P D s hs B hB H K hHK] with z hz
  have he : nativeProbePath P D s hs B hB H L cut z =
      nativeProbePath P D s hs B hB K L cut z := by
    change A617Settling.activityBlock _ 1 cut L=A617Settling.activityBlock _ 1 cut L
    rw [← activityWindow_native _ H L 1 hc hL,
      ← activityWindow_native _ H L 1 hc hL,hz]
  exact congrArg (fun f ↦ pathMaximum (P.m⁻¹ • f)) he

end
end MindFormal.A695LearningValue.LearningLeading
