import MindFormal.Example.A695LearningValue.LearningSchedule
import MindFormal.Example.A695LearningValue.LearningSourceWindow
import MindFormal.Tools.A695LearningValue.MaximumError
import MindFormal.Tools.A695LearningValue.WindowOU
import MindFormal.Tools.A695LearningValue.HalfNormalPassage
import MindFormal.Tools.A695LearningValue.PassageTransfer
import MindFormal.Run.ActualScalarPaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Carried A595Carried.Omission
open A617Settling
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeProbePath (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
    (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H L : ℝ≥0) (cut : ℝ) (z : Ω) :
    C(HorizonTime (L : ℝ), ℝ) :=
  activityBlock ((mixedExperiment P D s hs B hB H).supportHistory z) 1 cut L

theorem nativeProbePath_measurable (P : Parameters) (D : Display 2)
    (s : Sources 2 → ℝ) (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H L : ℝ≥0) (cut : ℝ) :
    Measurable (nativeProbePath P D s hs B hB H L cut) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact frozen_coordinate_measurable
    (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData (.inr (.inl 1)) (cut+t)

def nativeRecallMaximum (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
    (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H L : ℝ≥0) (cut : ℝ) (z : Ω) : ℝ :=
  pathMaximum (P.m⁻¹ • nativeProbePath P D s hs B hB H L cut z)

theorem nativeRecallMaximum_measurable (P : Parameters) (D : Display 2)
    (s : Sources 2 → ℝ) (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H L : ℝ≥0) (cut : ℝ) :
    Measurable (nativeRecallMaximum P D s hs B hB H L cut) :=
  (pathMaximum_continuous (L : ℝ)).measurable.comp
    ((nativeProbePath_measurable P D s hs B hB H L cut).const_smul P.m⁻¹)

/-- The scaled path event is exactly the actual positive awareness
event on the native probe, rather than a different read instrument. -/
theorem nativeRecall_event (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
    (hs : ∀ j, 0 < s j) (B : EquationGround Ω (Sources 2))
    (hB : CompletedEquationGround B) (H L : ℝ≥0) (cut : ℝ) (z : Ω) (α : ℝ) :
    α ≤ nativeRecallMaximum P D s hs B hB H L cut z ↔
      ∃ t : HorizonTime (L : ℝ), P.m*α ≤
        mindActivity (((mixedExperiment P D s hs B hB H).supportHistory z).state (cut+t)) 1 := by
  let f := nativeProbePath P D s hs B hB H L cut z
  have he : nativeRecallMaximum P D s hs B hB H L cut z=P.m⁻¹*pathMaximum f :=
    pathMaximum_scale L.coe_nonneg (inv_nonneg.mpr P.m_pos.le) f
  rw [he]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := pathMaximum_attained L.coe_nonneg f
    refine ⟨t,?_⟩
    change P.m*α ≤ f t
    rw [ht]
    exact (le_inv_mul_iff₀ P.m_pos).mp h
  · rintro ⟨t,ht⟩
    apply (le_inv_mul_iff₀ P.m_pos).mpr
    exact ht.trans (le_pathMaximum f t)

end
end MindFormal.A695LearningValue.LearningLeading
