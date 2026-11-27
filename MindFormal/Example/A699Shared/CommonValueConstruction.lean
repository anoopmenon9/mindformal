import MindFormal.Example.A699Shared.CommonValueRead
import MindFormal.Example.A699Shared.CommonSymmetry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def valueWorld (P : Parameters) (γ : ℝ≥0) (G : EquationGround Ω Coord) :
    ConstructedWorld (valueMind P γ) G where
  world := (world P G).world
  causal := (world P G).causal
  nonnegative := (world P G).nonnegative
  off_sensed := (world P G).off_sensed

def valueNoise (P : Parameters) (γ : ℝ≥0) : ConstantInstanceNoise (valueMind P γ) :=
  ⟨(constantNoise P).matrix, fun _ ↦ rfl⟩

/-- Full primitive native construction for the strict RP19 variant, with
opposite initial value offsets and the bounded monotone value read. -/
def valueData (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 2 1 Unit Unit Coord :=
  admittedConstantData (valueMind P γ) (valueMind_admission P γ) (valueNoise P γ)
    G hG (valueWorld P γ G) ⟨fun _ ↦ valueStart P δ, measurable_const⟩

def valueGlobal (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    PhysicalGlobalData 2 1 Unit Unit :=
  (valueData P γ δ G hG).toPhysicalNoiseData.globalData ω

theorem valueGlobal_start (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    (valueGlobal P γ δ G hG ω).state 0 = startValue P + valueOffset δ := by
  rw [physicalGlobal_state_zero]
  rfl

theorem ae_value_fields (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (valueGlobal P γ δ G hG ω).driver t =
        ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h, (valueGlobal P γ δ G hG ω).read t h = fun _ ↦ P.input t) := by
  filter_upwards [physicalBrownian_global_identification
    (valueData P γ δ G hG).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1, hω.2.1⟩

theorem value_focus_search_none (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ) :
    ∀ j, (((valueGlobal P γ δ G hG ω).native H true).search j).event = none := by
  apply native_schedule_quiet
  intro t _ _ i
  change min (_ - 0) ((0 : ℝ) - 1) < 0
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem value_pulse_zero (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (valueGlobal P γ δ G hG ω).pulse t = 0 :=
  native_schedule_quiet_pulse _ (value_focus_search_none P γ δ G hG ω t) t

theorem value_complete_run (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (valueData P γ δ G hG).toPhysicalBrownianData.EvaluatedCompleteRun :=
  completeRun_constantAmplitude _

theorem common_complete_run (P : Parameters)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (data P G hG).toPhysicalBrownianData.EvaluatedCompleteRun :=
  completeRun_constantAmplitude _

end
end MindFormal.A699Shared.CommonNoise
