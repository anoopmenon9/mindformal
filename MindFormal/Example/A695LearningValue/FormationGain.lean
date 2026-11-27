import MindFormal.Example.A695LearningValue.FormationCharges

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem presence (r : Unit → ℝ) : drift.presence r = r () := by
  simp [drift,canonicalPresenceData,mind,A595Carried.Source.withGain,Concept.withDrive,
    Concept.withResidue,EquationInstance.drift,RationalMind.toInstance,data]

theorem presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    drift.presenceDerivative r ()=1 := by
  have hh := data.presenceDerivative_eq data_admitted r hr ()
  change (data.drift data_admitted).presenceDerivative r ()=1
  simpa only [data,Rat.cast_one] using hh

theorem reward (u : Fin 4 → ℝ) (b : Fin 2) :
    drift.reward u b = if b=0 then u 0 else u 1 := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i : ℝ)*u i)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun j : Fin 4 ↦ (data.delivery b j : ℝ)*u j)]
  fin_cases b <;> norm_num [data]

theorem rate_one (l : Unit) : drift.rate l=1 := by
  norm_num [drift,canonicalPresenceData,mind,A595Carried.Source.withGain,Concept.withDrive,
    Concept.withResidue,EquationInstance.drift,RationalMind.toInstance,data]

theorem horizon_one (a : Unit) : drift.τ a=1 := by
  norm_num [drift,canonicalPresenceData,mind,A595Carried.Source.withGain,Concept.withDrive,
    Concept.withResidue,EquationInstance.drift,RationalMind.toInstance,data]

theorem gain_formula (z : Unit → Fin 2 → ℝ) :
    drift.gain z=1+2*(∑ a,∑ b,z a b)/(1+∑ a,∑ b,z a b) := by
  simp only [drift,canonicalPresenceData,mind,A595Carried.Source.withGain,EquationInstance.drift,
    PageFamily.gain,Saturation.ratio,Fintype.sum_unique,Fin.sum_univ_two]
  ring

def residual (u : Fin 4 → ℝ) (s : State) (b : Fin 2) : ℝ :=
  (if b=0 then u 0 else u 1) +
    ∑ j, (mindActivity s j-2*mindTrace s j ())*mindValue s j b ()

def gain (u : Fin 4 → ℝ) (s : State) : ℝ :=
  1+2*(|residual u s 0|+|residual u s 1|)/(1+|residual u s 0|+|residual u s 1|)

theorem residual_original (u : Fin 4 → ℝ) (s : State) (hs : PhysicalMindState s)
    (b : Fin 2) : assembledResidual drift u s () b=residual u s b := by
  have hd (j : Fin 4) : drift.presenceDerivative (mindTrace s j) ()=1 :=
    presence_derivative _ (hs.2 j)
  simp only [assembledResidual,assembledPresenceRate,reward,rate_one,horizon_one,
    Fintype.sum_unique,hd,presence,one_mul,div_one,residual]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem gain_original (u : Fin 4 → ℝ) (s : State) (hs : PhysicalMindState s) :
    drift.gain (fun a b ↦ |assembledResidual drift u s a b|)=gain u s := by
  rw [gain_formula]
  simp only [Fintype.sum_unique,Fin.sum_univ_two,residual_original u s hs,gain]
  congr 1
  ring

theorem gain_continuous (u : Fin 4 → ℝ) : Continuous (gain u) := by
  have hr (b : Fin 2) : Continuous (fun s : State ↦ residual u s b) := by
    unfold residual mindActivity mindTrace mindValue
    fun_prop
  have hm := (hr 0).abs.add (hr 1).abs
  have hd : ∀ s : State, 1+|residual u s 0|+|residual u s 1| ≠ 0 := by
    intro s
    positivity
  exact continuous_const.add ((hm.const_mul 2).div
    ((continuous_const.add (hr 0).abs).add (hr 1).abs) hd)

theorem input_one : input 1=0 := by
  funext i
  fin_cases i <;> norm_num [input,phase,slot,nextSlot]

theorem input_zero : input 0=0 := by
  funext i
  fin_cases i <;> norm_num [input,phase,slot,nextSlot]

theorem activity_one (i : Fin 4) : activity 1 i=if i=3 then 2 else 0 := by
  have h3 : smoothPulse 3 1=0 := smoothPulse_left (by norm_num)
  have h4 : smoothPulse 4 1=0 := smoothPulse_left (by norm_num)
  have h5 : smoothPulse 5 1=0 := smoothPulse_left (by norm_num)
  have h6 : smoothPulse 6 1=0 := smoothPulse_left (by norm_num)
  fin_cases i <;> norm_num [activity,h3,h4,h5,h6]

theorem value_one (pass : Bool) (i : Fin 4) (b : Fin 2) :
    mindValue (state pass 1) i b ()=if b=0 then 1/10 else 1/5 := by
  simp [mindValue,state]

theorem reference_gain_moves (pass : Bool) :
    gain (input 0) (state pass 0)=1 ∧ 3/2<gain (input 1) (state pass 1) := by
  constructor
  · simp [gain,residual,mindValue,state,input_zero]
  have hr (j : Fin 4) : 0 ≤ mindTrace (state pass 1) j () :=
    (state_physical pass (by norm_num : (0 : ℝ) ≤ 1)).2 j ()
  have hd : residual (input 1) (state pass 1) 1 ≤ -(2/5 : ℝ) := by
    have hx (j : Fin 4) : mindActivity (state pass 1) j=if j=3 then 2 else 0 :=
      activity_one j
    simp only [residual,input_one,Pi.zero_apply,value_one,hx,
      Fin.sum_univ_four]
    norm_num only [Fin.reduceEq,ite_false,ite_true]
    have h3 : mindTrace (state pass 1) 3 ()=2 := rfl
    rw [h3]
    linarith [hr 0,hr 1,hr 2]
  have hm : (2/5 : ℝ) ≤ |residual (input 1) (state pass 1) 0|+
      |residual (input 1) (state pass 1) 1| := by
    linarith [neg_le_abs (residual (input 1) (state pass 1) 1),
      abs_nonneg (residual (input 1) (state pass 1) 0)]
  have hp : 0 < 1+|residual (input 1) (state pass 1) 0|+
      |residual (input 1) (state pass 1) 1| := by positivity
  have hdiv : (1/2 : ℝ) <
      2*(|residual (input 1) (state pass 1) 0|+|residual (input 1) (state pass 1) 1|)/
        (1+|residual (input 1) (state pass 1) 0|+|residual (input 1) (state pass 1) 1|) :=
    (lt_div_iff₀ hp).mpr (by linarith)
  unfold gain
  linarith

end
end MindFormal.A695LearningValue.Formation
