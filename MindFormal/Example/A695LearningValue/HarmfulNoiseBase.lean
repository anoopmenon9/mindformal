import MindFormal.Example.A695LearningValue.HarmfulCause
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.A695LearningValue.ReferenceControl
import MindFormal.Run.A695LearningValue.FiniteScheduleTransfer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem input_norm : ‖input‖ ≤ 3 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
  intro i
  simp only [input]
  split_ifs <;> norm_num

def world (eps : ℝ) (G : EquationGround Ω Sources) :
    ConstructedWorld (mind eps fixedPause) G where
  world := fun _ _ _ ↦ input
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨3,by norm_num,fun _ _ ↦ by simpa [strictPastInput] using input_norm⟩ }
  nonnegative := by
    intro _ _ _ _ _ i
    dsimp [strictPastInput,input]
    split_ifs <;> norm_num
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (by simp [mind,Holding.withClock,data,RationalMind.toInstance]))

def experiment (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 3 2 Unit Unit Sources where
  mind := mind eps fixedPause
  admission := admitted heps fixedPause
  constant := constant eps fixedPause
  ground := G
  completed := hG
  world := world eps G
  start := ⟨fun _ ↦ initial fixedPause,measurable_const⟩

abbrev noiseData (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :=
  (experiment eps heps G hG).data.toPhysicalNoiseData

def actual (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  (noiseData eps heps G hG).globalData ω

theorem actual_input (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω) (t : ℝ) :
    (actual eps heps G hG ω).input t = input := by
  change (if (noiseData eps heps G hG).Good ω then input else (0 : Fin 3 → ℝ)) = input
  rw [ite_eq_left hg]

theorem ref_input_bound (H : ℝ≥0) :
    ∀ t ∈ Icc 0 (H : ℝ),‖(ref 1 fixedPause H).input t‖ ≤ 3 := by
  intro t ht
  rw [(ResponsivePerturbation.reference_input_mode (R 1 fixedPause) rfl H t ht).1,R_input]
  exact input_norm

def compare (H : ℝ≥0) : ControlledPath (R 1 fixedPause).data H :=
  referenceControl (ref 1 fixedPause H) ⟨3,by norm_num,ref_input_bound H⟩

def noiseReferenceBound (H : ℝ≥0) : ℝ := ‖(ref 1 fixedPause H).path‖

def corridorError (H : ℝ≥0) (δ dw : ℝ) : ℝ :=
  learningCorridorError (R 1 fixedPause).data (R 1 fixedPause).regular H 3
    (noiseReferenceBound H) δ 0 dw 0 0

end
end MindFormal.A695LearningValue.Harmful
