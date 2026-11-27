import MindFormal.Example.A695LearningValue.LargePair
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.A695LearningValue.ReferenceControl

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def world (eps : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind eps) G where
  world := fun t _ _ ↦ input t
  causal := {
    joint := input_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun _ ↦ input_measurable.comp
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨100,by norm_num,fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
        intro i
        change |input t i| ≤ 100
        rw [abs_of_nonneg (input_nonnegative t i)]
        exact (input_bounds t i).2⟩ }
  nonnegative := fun _ _ _ t _ ↦ input_nonnegative t
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (by simp [mind,data,ValueWitnesses.NeutralFocus.data,
      RationalMind.toInstance]))

def experiment (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 Unit Unit Coord where
  mind := mind eps
  admission := admitted heps
  constant := constant eps
  ground := G
  completed := hG
  world := world eps G
  start := ⟨fun _ ↦ initial winner a,measurable_const⟩

abbrev noiseData (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  (experiment eps heps winner a G hG).data.toPhysicalNoiseData

def actual (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :=
  (noiseData eps heps winner a G hG).globalData ω

theorem input_max (t : ℝ) : input (max t 0) = input t := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  rw [max_eq_right (not_le.mp ht).le]
  funext i
  have htS : t < switchTime := by linarith [switchTime_ge_two]
  have hS : (0:ℝ) < switchTime := by linarith [switchTime_ge_two]
  simp only [input,ite_eq_left htS,ite_eq_left hS]

theorem actual_input (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps winner a G hG).Good ω) (t : ℝ) :
    (actual eps heps winner a G hG ω).input t = input t := by
  change (if (noiseData eps heps winner a G hG).Good ω then
    input (max t 0) else (0 : Fin 2 → ℝ)) = _
  rw [ite_eq_left hg,input_max]

theorem actual_first_focus (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hzero : a = 0 → winner = 0) (H : ℝ≥0) :
    (((actual eps heps winner a G hG ω).native H true).search 0).event = some (0,winner) :=
  Neutral.first_focus_of_start _ eps winner a rfl rfl hzero H

theorem ref_input_bound (winner : Fin 2) (a H : ℝ≥0) :
    ∀ t ∈ Icc 0 (H : ℝ), ‖(ref 1 winner a H).input t‖ ≤ 100 := by
  intro t ht
  rw [(ResponsivePerturbation.reference_input_mode (R 1 winner a) rfl H t ht).1,
    R_input]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (input_nonnegative t i)]
  exact (input_bounds t i).2

def compare (winner : Fin 2) (a H : ℝ≥0) : ControlledPath (R 1 winner a).data H :=
  referenceControl (ref 1 winner a H) ⟨100,by norm_num,ref_input_bound winner a H⟩

def noiseReferenceBound (winner : Fin 2) (a H : ℝ≥0) : ℝ := ‖(ref 1 winner a H).path‖

end
end MindFormal.A695LearningValue.Large
