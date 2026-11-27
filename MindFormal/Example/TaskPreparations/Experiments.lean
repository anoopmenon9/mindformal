import MindFormal.Example.TaskPreparations.Native
import MindFormal.Example.TaskPreparations.Streams
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! The four worked minds as original StateExperiments. Random presentations
are received at time zero and every later native act enters the same causal world. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def checkingExperiment (strength : ℚ) (G : EquationGround Ω (Coord 8))
    (hG : CompletedEquationGround G) (χ : Ω → ℝ)
    (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) : StateExperiment Ω 8 2 Unit Unit (Coord 8) :=
  experiment (checkingData strength) (checking_admissible strength)
    (table_loading _ _ _ _ _ _ _ _ _)
    (by intro i; fin_cases i <;> norm_num [checkingData, data, checkingStart])
    (by intro i; fin_cases i <;> norm_num [checkingData, data, checkingTrace])
    G hG 10 (drawnWorld (mind (checkingData strength) (checking_admissible strength)) rfl G
      (fun ω ↦ checkingReceived (χ ω)) (fun ω ↦ checking_received_nonnegative (hχ ω))
      (by
        let : MeasurableSpace Ω := G.filtration 0
        apply Measurable.of_eval
        intro i
        fin_cases i <;> simp only [checkingReceived] <;> fun_prop)
      10 checkingCode checking_code)

def learnerExperiment (speed : ℚ) (hs : 0 < speed) (G : EquationGround Ω (Coord 5))
    (hG : CompletedEquationGround G) : StateExperiment Ω 5 2 Unit Unit (Coord 5) :=
  experiment (learnerData speed) (learner_admissible speed hs)
    (table_loading _ _ _ _ _ _ _ _ _)
    (by intro i; fin_cases i <;> norm_num [learnerData, data, learnerStart])
    (by intro i; fin_cases i <;> norm_num [learnerData, data, learnerTrace])
    G hG 2 (world (mind (learnerData speed) (learner_admissible speed hs)) rfl G
      learnerReceived learner_received_nonnegative (1 / 2) learnerCode learner_code)

def designExperiment (bar : ℚ) (f g : ℝ)
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10))
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    StateExperiment Ω 10 2 Unit Unit (Coord 10) :=
  experiment (designData bar) (design_admissible bar)
    (table_loading _ _ _ _ _ _ _ _ _)
    (by intro i; fin_cases i <;> norm_num [designData, data, designStart])
    (by intro i; fin_cases i <;> norm_num [designData, data, designTrace])
    G hG 10 (world (mind (designData bar) (design_admissible bar)) rfl G
      (designReceived f g) (design_received_nonnegative hf hg) 10 designCode design_code)

def detectionExperiment (strength : ℚ) (G : EquationGround Ω (Coord 6))
    (hG : CompletedEquationGround G) (μ : Ω → ℝ)
    (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ) : StateExperiment Ω 6 2 Unit Unit (Coord 6) :=
  experiment (detectionData strength) (detection_admissible strength)
    (table_loading _ _ _ _ _ _ _ _ _)
    (by intro i; fin_cases i <;> norm_num [detectionData, data, detectionStart])
    (by intro i; fin_cases i <;> norm_num [detectionData, data, detectionTrace])
    G hG 10 (drawnWorld (mind (detectionData strength) (detection_admissible strength)) rfl G
      (fun ω ↦ detectionInput (μ ω)) (fun ω ↦ detection_received_nonnegative (hμ ω))
      (by
        let : MeasurableSpace Ω := G.filtration 0
        apply Measurable.of_eval
        intro i
        fin_cases i <;> simp only [detectionInput] <;> fun_prop)
      10 detectionCode detection_code)

end
end MindFormal.TaskPreparations
