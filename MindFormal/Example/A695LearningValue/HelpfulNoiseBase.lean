import MindFormal.Example.A695LearningValue.HelpfulCertificates
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.A695LearningValue.ReferenceControl
import MindFormal.Run.A695LearningValue.FiniteScheduleTransfer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def world (eps : ℝ) (G : EquationGround Ω Sources) : ConstructedWorld (mind eps) G where
  world := fun _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨0,le_rfl,fun _ _ ↦ by simp [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ le_rfl
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (by simp [mind,Holding.withClock,data,RationalMind.toInstance]))

def experiment (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 2 Unit Unit Sources where
  mind := mind eps
  admission := admitted heps
  constant := constant eps
  ground := G
  completed := hG
  world := world eps G
  start := ⟨fun _ ↦ initial,measurable_const⟩

abbrev noiseData (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :=
  (experiment eps heps G hG).data.toPhysicalNoiseData

def actual (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  (noiseData eps heps G hG).globalData ω

theorem actual_input (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (actual eps heps G hG ω).input t=0 := by
  change (if (noiseData eps heps G hG).Good ω then 0 else (0:Fin 2→ℝ))=0
  split_ifs <;> rfl

theorem ref_input_bound (H : ℝ≥0) :
    ∀ t∈Icc 0 (H:ℝ), ‖(ref 1 H).input t‖≤0 := by
  intro t ht
  rw [(ResponsivePerturbation.reference_input_mode (R 1) rfl H t ht).1,R_input]
  simp

def compare (H : ℝ≥0) : ControlledPath (R 1).data H :=
  referenceControl (ref 1 H) ⟨0,le_rfl,ref_input_bound H⟩

def noiseReferenceBound (H : ℝ≥0) : ℝ := ‖(ref 1 H).path‖

def corridorError (H : ℝ≥0) (δ dw : ℝ) : ℝ :=
  learningCorridorError (R 1).data (R 1).regular H 0
    (noiseReferenceBound H) δ 0 dw 0 0

end
end MindFormal.A695LearningValue.Helpful
