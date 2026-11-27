import MindFormal.Example.A695LogicPaper.TC7NativeWorld
import MindFormal.Run.ActualWriting
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal BigOperators

variable {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ)

theorem small_loading_row (c : CoordinateIndex (Fin 6) 1 Unit Unit)
    (z : InstanceArguments 6 1 Unit Unit) :
    ∑ k,((smallInstance hν hlam ε hε noise).amplitude z c k)^2 ≤ noise^2 := by
  rcases c with c | (c | (c | c)) <;>
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,sq_nonneg]

theorem small_reads (y : NativeReadState 1 Unit) :
    (smallInstance hν hlam ε hε noise).reads.attention y=y.val.1 ∧
      (smallInstance hν hlam ε hε noise).reads.output y=y.val.1 := by
  simp [smallInstance,smallData,omissionData,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply]

theorem small_fields (G : PhysicalGlobalData 6 1 Unit Unit)
    (hd : G.data=(smallInstance hν hlam ε hε noise).drift) :
    G.data.activity.ν=(ν : ℝ) ∧ G.data.rate ()=(lam : ℝ) ∧
    G.data.activity.σ=1 ∧ G.data.activity.g=(1/100 : ℝ) ∧ G.data.β=(1/2 : ℝ) ∧
    (∀ t,actualGain G t=(writeGain : ℝ)) ∧
    (∀ j t,actualPresence G j t=mindTrace (G.state t) j ()) ∧
    G.data.transform.ψ=(fun z ↦ ε*max z 0) ∧
    (∀ u q v,G.data.drive u q v=u+q*(focusDrive : ℝ)) ∧
    (∀ r,G.data.residue r=controlledResidue ε (r ())) := by
  simp [actualGain,actualPresence,hd,smallInstance,smallData,omissionData,
    RationalMind.toInstance,EquationInstance.drift,scaledPositivePart,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)
    (H : ℝ≥0) (u : ℝ → Fin 6 → ℝ) (hu : Measurable u) {U : ℝ}
    (hU : 0 ≤ U) (hub : ∀ t,‖u t‖ ≤ U) (hun : ∀ t,0 ≤ u t)

local notation "E" => smallExperiment hν hlam ε hε noise hn ground complete H u hu hU hub hun

theorem small_experiment_input (ω : Ω) (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) : ((E).supportHistory ω).input t=u t := by
  simp only [StateExperiment.supportHistory,PhysicalGlobalData.input,
    PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht]
  rfl

theorem small_experiment_start (ω : Ω) : ((E).supportHistory ω).state 0=smallState 0 := by
  rw [physicalGlobal_state_zero]
  rfl

theorem small_experiment_data (ω : Ω) :
    ((E).supportHistory ω).data=(smallInstance hν hlam ε hε noise).drift := rfl

end
end MindFormal.A695LogicPaper.TC7
