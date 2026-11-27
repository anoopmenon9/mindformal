import MindFormal.Example.A695LearningValue.LearningOriginalRows
import MindFormal.Run.A695LearningValue.NativeSourceBinding
import MindFormal.Run.A695LearningValue.NativeInputProbability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Carried A595Carried.Omission
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

def mixedPathSystem : FinitePathSystem N 1 Unit Unit (Sources N) :=
  let _ := B
  let _ := hB
  let _ := H
  { data := canonicalPresenceData (mixedMind N P s).drift
    regular := canonicalPresence_regular_of_primitives _
      (mixed_admission N P s hs).regular
      (mixed_admission N P s hs).presence_derivative_lipschitz
    rate_nonneg := fun l ↦ ((mixed_admission N P s hs).rate_positive l).le
    start := start N
    program := D.program
    pause := (mixedMind N P s).pause
    pause_pos := (mixed_admission N P s hs).pause_positive
    reads := (mixedMind N P s).reads
    matrix := CoholdingExample.anisotropicMatrix s
    trace_zero := by
      intro i l j
      simp [CoholdingExample.anisotropicMatrix,CoholdingExample.rationalLoading] }

theorem mixedBrownian : BrownianFiltration B.μ B.filtration B.brownian :=
  ⟨B.isBrownian,B.adapted,B.joint_independent,B.future_independent⟩

/-- The full original driver, with the deterministic trace coordinates
included. The identity is simultaneous through the chosen finite horizon. -/
theorem mixed_original_driver : ∀ᵐ z ∂B.μ, ∀ t ≤ H, ∀ c,
    ((mixedExperiment P D s hs B hB H).supportHistory z).driver t c =
      ∑ j, CoholdingExample.anisotropicMatrix s c j*B.brownian j t z := by
  filter_upwards [mixed_original_rows P D s hs B hB H] with z hz t ht c
  rcases c with ij | (i | (iba | il))
  · simpa [CoholdingExample.anisotropicMatrix,
      CoholdingExample.rationalLoading,noiseRow,apply_ite,ite_mul] using
      hz t ht (.inl ij)
  · simpa [CoholdingExample.anisotropicMatrix,
      CoholdingExample.rationalLoading,noiseRow,apply_ite,ite_mul] using
      hz t ht (.inr (.inl i))
  · simpa [CoholdingExample.anisotropicMatrix,
      CoholdingExample.rationalLoading,noiseRow,apply_ite,ite_mul] using
      hz t ht (.inr (.inr iba))
  · simpa [CoholdingExample.anisotropicMatrix,CoholdingExample.rationalLoading,
      mindTrace] using
      ((mixedExperiment P D s hs B hB H).supportHistory z).driver_trace t il.1 il.2

/-- The source functional is the actual native finite path. It can be
read at any shorter horizon without extending a finite driver identity. -/
theorem mixed_path_binding (a : ℝ≥0) (ha : a ≤ H) : ∀ᵐ z ∂B.μ,
    nativeCompactPath ((mixedExperiment P D s hs B hB H).supportHistory z) a =
      physicalPathValue ((mixedPathSystem P D s hs B hB H).path a
        (sourcePaths (mixedBrownian B) a z)) := by
  classical
  let S := (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData
  apply native_source_binding S (mixedBrownian B) (mixedPathSystem P D s hs B hB H) a
    rfl (fun _ ↦ rfl) rfl rfl
  · filter_upwards [physicalBrownian_good_ae S] with z hz t h
    change (if S.Good z then D.input t else 0) = D.input t
    rw [ite_eq_left hz]
  · filter_upwards [mixed_original_driver P D s hs B hB H] with z hz t ht c
    exact hz t (ht.trans ha) c

end
end MindFormal.A695LearningValue.LearningLeading
