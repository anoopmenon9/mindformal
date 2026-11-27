import MindFormal.Example.A695LearningValue.LearningPathSystem

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

def mixedPhysicalNoiseData :
    PhysicalNoiseData Ω N 1 Unit Unit (Sources N)
      (driverCase Ω (CoordinateIndex (Fin N) 1 Unit Unit) (Sources N)) :=
  (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData

instance mixedNativeProbability :
    IsProbabilityMeasure (mixedPhysicalNoiseData P D s hs B hB H).μ := B.probability

theorem mixed_native_brownian :
    BrownianFiltration (mixedPhysicalNoiseData P D s hs B hB H).μ
      (mixedPhysicalNoiseData P D s hs B hB H).filtration B.brownian := mixedBrownian B

theorem mixed_native_data :
    (mixedPhysicalNoiseData P D s hs B hB H).data=
      canonicalPresenceData (mixedMind N P s).drift := rfl

theorem mixed_path_data : (mixedPathSystem P D s hs B hB H).data=
    canonicalPresenceData (mixedMind N P s).drift := rfl

theorem mixed_native_start (z : Ω) :
    (mixedPhysicalNoiseData P D s hs B hB H).start z=start N := rfl

theorem mixed_path_start : (mixedPathSystem P D s hs B hB H).start=start N := rfl

theorem mixed_native_pause :
    (mixedPhysicalNoiseData P D s hs B hB H).pause=(mixedMind N P s).pause := rfl

theorem mixed_native_reads :
    (mixedPhysicalNoiseData P D s hs B hB H).reads=(mixedMind N P s).reads := rfl

theorem mixed_input_compat (E : Display N) :
    (mixedPhysicalNoiseData P D s hs B hB H).data=(mixedPathSystem P E s hs B hB H).data ∧
    (∀ z, (mixedPhysicalNoiseData P D s hs B hB H).start z=
      (mixedPathSystem P E s hs B hB H).start) ∧
    (mixedPhysicalNoiseData P D s hs B hB H).pause=(mixedPathSystem P E s hs B hB H).pause ∧
    (mixedPhysicalNoiseData P D s hs B hB H).reads=(mixedPathSystem P E s hs B hB H).reads := by
  refine ⟨(mixed_native_data P D s hs B hB H).trans (mixed_path_data P E s hs B hB H).symm,
    fun z ↦ (mixed_native_start P D s hs B hB H z).trans
      (mixed_path_start P E s hs B hB H).symm,?_,?_⟩
  · exact mixed_native_pause P D s hs B hB H
  · exact mixed_native_reads P D s hs B hB H

theorem mixed_input_read :
    ∀ᵐ z ∂(mixedPhysicalNoiseData P D s hs B hB H).μ, ∀ t : ℝ≥0, ∀ h,
      ((mixedPhysicalNoiseData P D s hs B hB H).globalData z).read t h = D.input t := by
  classical
  filter_upwards [physicalBrownian_good_ae (mixedPhysicalNoiseData P D s hs B hB H)]
    with z hz t h
  change (if (mixedPhysicalNoiseData P D s hs B hB H).Good z then D.input t else 0)=D.input t
  rw [ite_eq_left hz]

theorem mixed_input_bound (E : Display N) (t : ℝ≥0) :
    ‖E.input t‖ ≤ (1 : ℝ) ∧ ‖D.input t‖ ≤ (1 : ℝ) := by
  let h : FiniteActionHistory (Fin N) :=
    ⟨fun _ ↦ emptyActionSlot _,⟨0,fun _ _ ↦ rfl⟩⟩
  exact ⟨E.program.bounded (t,h),D.program.bounded (t,h)⟩

theorem mixed_input_loading (E : Display N) (z : Sources N → ℝ) (c) :
    (∑ j, (mixedPathSystem P E s hs B hB H).matrix c j*z j)=
      AccessibleOutcome.fullLoading (Λ := Unit)
        (CoholdingExample.anisotropicLoading N s hs) z c :=
  CoholdingExample.anisotropic_loading_eq N base s hs z c

theorem mixed_input_driver :
    ∀ᵐ z ∂(mixedPhysicalNoiseData P D s hs B hB H).μ, ∀ t ≤ H,
      ((mixedPhysicalNoiseData P D s hs B hB H).globalData z).driver t =
        AccessibleOutcome.fullLoading (CoholdingExample.anisotropicLoading N s hs)
          (fun j ↦ B.brownian j t z) := by
  filter_upwards [mixed_original_driver P D s hs B hB H] with z hz t ht
  ext c
  exact (hz t ht c).trans (mixed_input_loading P s hs B hB H D _ c)

end
end MindFormal.A695LearningValue.LearningLeading
