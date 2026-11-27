import MindFormal.Example.A695LogicPaper.TC7Plan

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {ε : ℝ} (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε)

def planHorizon : ℝ≥0 := ⟨11/10+P.τ+P.L,by linarith [P.τ_bounds.1,P.L_bounds.1]⟩

def planInput (continued : Bool) : ℝ → Fin 6 → ℝ :=
  protocolInput continued (instructionLoad ε) (cueLoad ε (phaseTolerance ε))
    ε (P.ν : ℝ) (11/10+P.τ)

include hε in
theorem plan_input_nonnegative (continued : Bool) (t : ℝ) : 0 ≤ planInput P continued t :=
  protocol_nonnegative continued (instruction_load_nonneg ε)
    (cue_load_budget hε.1 (phase_tolerance_bounds hε).1.1).1 _ _ _ _

def planInputBound (ε : ℝ) : ℝ := instructionLoad ε+cueLoad ε (phaseTolerance ε)+9/ε+24

include hε in
theorem plan_input_bound_nonneg : 0 ≤ planInputBound ε := by
  have h4 := instruction_load_nonneg ε
  have h2 := (cue_load_budget hε.1 (phase_tolerance_bounds hε).1.1).1
  unfold planInputBound
  positivity [hε.1]

include hε in
theorem plan_input_bound (continued : Bool) (t : ℝ) :
    ‖planInput P continued t‖ ≤ planInputBound ε :=
  protocol_bound continued (instruction_load_nonneg ε)
    (cue_load_budget hε.1 (phase_tolerance_bounds hε).1.1).1
    ⟨hε.1,by linarith [hε.2]⟩ (Rat.cast_pos.mpr P.hν).le _ _

/-- Both finite protocols run the same admitted mind, original ground,
start and native clocks. Their primitive time inputs alone differ. -/
def planExperiment {Ω : Type*} [MeasurableSpace Ω] (noise : ℝ) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)
    (continued : Bool) : StateExperiment Ω 6 1 Unit Unit Unit :=
  smallExperiment P.hν P.hlam ε hε.1 noise hn ground complete (planHorizon P)
    (planInput P continued) (protocol_measurable _ _ _ _ _ _)
    (plan_input_bound_nonneg hε) (plan_input_bound hε P continued)
    (plan_input_nonnegative hε P continued)

end
end MindFormal.A695LogicPaper.TC7
