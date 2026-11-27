import MindFormal.Example.A630EncounterLaws.OppositePrimitives
import MindFormal.Run.A640Settings.TraceTangent
import MindFormal.Tools.A640Settings.SecondSign

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set Filter A595Carried A640Settings
open scoped BigOperators NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev drift (k : Fin 3) (up high : Bool) := (reference k up high).data
def velocity (k : Fin 3) (up high : Bool) : State :=
  assembledDrift (drift k up high) input focus initial.val
def extended (k : Fin 3) (up high : Bool) : ℝ → State :=
  tangentExtension ((comparison k up high).path.IccExtend horizon.coe_nonneg) (velocity k up high)

theorem comparison_state (k : Fin 3) (up high : Bool) (t : ℝ)
    (ht : t∈Icc (0:ℝ) horizon) :
    (comparison k up high).path.IccExtend horizon.coe_nonneg t=(reference k up high).state t :=
  ResponsivePerturbation.reference_state _ rfl horizon t ht

theorem comparison_initial (k : Fin 3) (up high : Bool) :
    (comparison k up high).path.IccExtend horizon.coe_nonneg 0=initial.val := by
  rw [comparison_state _ _ _ 0 ⟨le_rfl,horizon.coe_nonneg⟩]
  exact physicalGlobal_state_zero _

theorem extended_initial (k : Fin 3) (up high : Bool) : extended k up high 0=initial.val := by
  rw [extended,tangentExtension_nonnegative _ _ le_rfl,comparison_initial]

theorem extended_derivative (k : Fin 3) (up high : Bool) :
    HasDerivAt (extended k up high) (velocity k up high) 0 := by
  apply tangentExtension_hasDerivAt
  have hh := learningReference_hasDerivWithinAt (reference k up high).regular
    (comparison k up high) (a:=0) (b:=horizon) (t:=0) le_rfl le_rfl
    (by
      constructor
      · rfl
      · change (0:ℝ)<1/2; norm_num)
    (show ContinuousOn (comparison k up high).input (Ico 0 horizon) from continuousOn_const)
    (show ContinuousOn (comparison k up high).mode (Ico 0 horizon) from continuousOn_const)
  change HasDerivWithinAt ((comparison k up high).path.IccExtend horizon.coe_nonneg)
    (assembledDrift (drift k up high) input focus
      ((comparison k up high).path.IccExtend horizon.coe_nonneg 0)) (Ici 0) 0 at hh
  rw [comparison_initial] at hh
  exact hh

theorem extended_eq_native (k : Fin 3) (up high : Bool) {t : ℝ}
    (ht : t∈Icc (0:ℝ) horizon) : extended k up high t=(reference k up high).state t := by
  rw [extended,tangentExtension_nonnegative _ _ ht.1,comparison_state _ _ _ t ht]

theorem native_derivative (k : Fin 3) (up high : Bool) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) horizon) :
    HasDerivAt ((comparison k up high).path.IccExtend horizon.coe_nonneg)
      (assembledDrift (drift k up high) input focus
        ((comparison k up high).path.IccExtend horizon.coe_nonneg t)) t :=
  reference_hasDerivAt_interior (reference k up high).regular
    (comparison k up high) continuousOn_const continuousOn_const ht

def port (up : Bool) : Fin 3 := if up then 2 else 0
def score (k : Fin 3) (up : Bool) (s : State) : ℝ :=
  mindActivity s (port up)+if k=1 then
    (1/100)*(mindValue s (port up) 0 ()-mindValue s (port up) 1 ()) else 0
def scorePath (k : Fin 3) (up high : Bool) (t : ℝ) := score k up (extended k up high t)

theorem score_derivative {s : ℝ → State} {v : State} {t : ℝ}
    (hs : HasDerivAt s v t) (k : Fin 3) (up : Bool) :
    HasDerivAt (fun t ↦ score k up (s t)) (score k up v) t := by
  have hx := hasDerivAt_pi.mp hs (.inr (.inl (port up)))
  by_cases hk : k=1
  · simp only [score,hk,ite_true]
    exact hx.add
      (((hasDerivAt_pi.mp hs (.inr (.inr (.inl (port up,0,()))))).sub
        (hasDerivAt_pi.mp hs (.inr (.inr (.inl (port up,1,())))))).const_mul (1/100))
  · simp only [score,hk,ite_false,add_zero]
    exact hx

theorem scorePath_initial (k : Fin 3) (up high : Bool) :
    scorePath k up high 0=if up then 3/10 else 1/5 := by
  rw [scorePath,extended_initial]
  cases up <;> simp [score,port,initial,mindActivity,mindValue]

theorem scorePath_derivative (k : Fin 3) (up high : Bool) :
    HasDerivAt (scorePath k up high) (score k up (velocity k up high)) 0 :=
  score_derivative (extended_derivative k up high) k up

theorem reward (k : Fin 3) (up high : Bool) (b : Fin 2) :
    (drift k up high).reward input b= ![(1:ℝ),1/2] b := by
  change (∑ i : {i : Fin 3 // i∈(data k up high).primary},
    ((data k up high).delivery b i.val:ℝ)*input i.val)=_
  rw [← Finset.sum_subtype (data k up high).primary (fun _ ↦ Iff.rfl)
    (fun i ↦ ((data k up high).delivery b i:ℝ)*input i)]
  fin_cases b <;> norm_num [data,input]

theorem residual_initial (k : Fin 3) (up high : Bool) :
    assembledResidual (drift k up high) input initial.val ()= ![(1:ℝ),1/2] := by
  rw [zero_bank_residual _ _ _ (by intros; rfl)]
  funext b
  exact reward k up high b

set_option maxHeartbeats 1600000 in
-- Evaluate the finite primitive family, including every normalization-pool term.
theorem velocity_activity (k : Fin 3) (up high : Bool) (i : Fin 3) :
    mindActivity (velocity k up high) i=
      (if i=2 then (if k=2 ∧ high then 325/576 else 225/476)
        else if k=2 ∧ high then 125/576 else 125/476)-1/20-
          ![(1:ℝ)/5,1/5,3/10] i := by
  fin_cases k <;> cases up <;> cases high <;> fin_cases i <;>
    norm_num [velocity,drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,input,focus,heldMode,initial,mindActivity,mindTrace,
      mindValue,mindRelation,assembledDrift,normalizedTarget,pool,assembledInputs,rawInput,
      positivePartTransform,oneContentDriftData,Fin.sum_univ_succ]

theorem velocity_value (k : Fin 3) (up high : Bool) (i : Fin 3) (b : Fin 2) :
    mindValue (velocity k up high) i b ()=
      (1/4)*(if k=1 ∧ high ∧ b=(if up then 0 else 1) then 2 else 1)*
        ![(1:ℝ),1/2] b := by
  change (drift k up high).presence (mindTrace initial.val i)*(drift k up high).η b*
    (drift k up high).response (assembledResidual (drift k up high) input initial.val ()) b=_
  rw [residual_initial]
  fin_cases k <;> cases up <;> cases high <;> fin_cases b <;>
    norm_num [drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,initial,mindTrace,Fin.sum_univ_succ]

theorem score_velocity (k : Fin 3) (up high : Bool) :
    score k up (velocity k up high)=
      (if up then (if k=2 ∧ high then 325/576 else 225/476)-7/20
        else (if k=2 ∧ high then 125/576 else 125/476)-1/4)+
        if k=1 then (if high then (if up then 3/800 else 0) else 1/800) else 0 := by
  rw [score,velocity_activity]
  simp only [velocity_value]
  fin_cases k <;> cases up <;> cases high <;> norm_num [port]

end
end MindFormal.A630EncounterLaws.Opposite
