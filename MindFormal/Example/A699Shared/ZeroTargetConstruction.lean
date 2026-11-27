import MindFormal.Example.A699Shared.ZeroTargetPrimitives
import MindFormal.Tools.A699Shared.OUMeanBarriers
import MindFormal.Tools.A699Shared.ZeroBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.ZeroTargetWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨(mind P).amplitude (0, 0, 0), fun _ ↦ rfl⟩

def world (P : Parameters) (G : EquationGround Ω Coord) : ConstructedWorld (mind P) G :=
  let W := A641Awareness.ZeroTargets.world P G
  { world := W.world
    causal := W.causal
    nonnegative := W.nonnegative
    off_sensed := W.off_sensed }

def data (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x : ℝ≥0) (v : Fin 2 → ℝ) : ConstantAmplitudeData Ω 1 2 Unit Unit Coord :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ A641Awareness.ZeroTargets.start x v, measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x : ℝ≥0) (v : Fin 2 → ℝ) (ω : Ω) : PhysicalGlobalData 1 2 Unit Unit :=
  (data P G hG x v).toPhysicalNoiseData.globalData ω

/-- Existence and the full II/III/D4/native equations of this nonempty
family come from primitive admission, not from a supplied successful path. -/
theorem complete_run (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) :
    (data P G hG x v).toPhysicalBrownianData.EvaluatedCompleteRun :=
  admitted_complete_run _ (admission P) _ G hG _ _

def activity (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x : ℝ≥0) (v : Fin 2 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mindActivity ((global P G hG x v ω).state t) 0

theorem activity_continuous (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (ω : Ω) :
    Continuous fun t ↦ activity P G hG x v t ω := by
  exact ((continuous_apply (.inr (.inl 0))).comp
    (global P G hG x v ω).state.continuous).comp NNReal.continuous_coe

theorem activity_measurable (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (t : ℝ≥0) :
    Measurable (activity P G hG x v t) :=
  frozen_coordinate_measurable (data P G hG x v).toPhysicalNoiseData (.inr (.inl 0)) t

theorem activity_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (ω : Ω) :
    activity P G hG x v 0 ω = x := by
  change (global P G hG x v ω).state 0 (.inr (.inl 0)) = x
  rw [physicalGlobal_state_zero]
  rfl

theorem driver_activity (P : Parameters) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) :
    ((constantNoise P).noise G).driver.path t ω (.inr (.inl 0)) =
      P.noise * G.brownian (.inr (.inl 0)) t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    constantNoise, mind, A641Awareness.ZeroTargets.mind, UnconfinedLearning.mind]

theorem ae_driver (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0,
      (global P G hG x v ω).driver t (.inr (.inl 0)) =
        P.noise * zeroBrownian (G.isBrownian (.inr (.inl 0))) t ω := by
  filter_upwards [physicalBrownian_global_identification (data P G hG x v).toPhysicalNoiseData,
    zeroBrownian_original (G.isBrownian (.inr (.inl 0)))] with ω he hz t
  change ((data P G hG x v).toPhysicalNoiseData.globalData ω).driver t (.inr (.inl 0)) = _
  rw [he.1]
  change ((constantNoise P).noise G).driver.path t ω (.inr (.inl 0)) = _
  rw [driver_activity, hz t]

end
end MindFormal.A699Shared.ZeroTargetWitness
