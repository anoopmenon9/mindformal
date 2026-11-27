import MindFormal.Example.A630EncounterLaws.OppositeCalculus
import MindFormal.Tools.A640Settings.TraceTangent

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set Filter A595Carried A640Settings
open scoped BigOperators NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem gain_relation_velocity (up high : Bool) (i j : Fin 3) :
    mindRelation (velocity 0 up high) i j=
      (1/4)*((1/2)*(if i=2 then 2 else 1)+
        (1/2)*![(1:ℝ)/5,1/5,3/10] i)*(if high then 16/5 else 8/5) := by
  change ((1-(drift 0 up high).β)*(drift 0 up high).presence (mindTrace initial.val j)*
    ((drift 0 up high).drive (input i) (focus i) (mindValue initial.val i)-
      ∑ l,mindRelation initial.val i l*mindActivity initial.val l)+
    (drift 0 up high).β*mindActivity initial.val i*
      ((drift 0 up high).presence (mindTrace initial.val j)-mindRelation initial.val i j))*
    (drift 0 up high).gain (fun a b ↦ |assembledResidual (drift 0 up high) input initial.val a b|)=_
  have hres (a : Unit) : assembledResidual (drift 0 up high) input initial.val a=
      ![(1:ℝ),1/2] := by cases a; exact residual_initial 0 up high
  simp_rw [hres]
  cases high <;> fin_cases i <;>
    norm_num [drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,input,focus,heldMode,initial,mindActivity,mindTrace,
      mindValue,mindRelation,PageFamily.gain,Saturation.ratio,Fin.sum_univ_succ]

theorem gain_trace_velocity (up high : Bool) (j : Fin 3) :
    mindTrace (velocity 0 up high) j ()= ![(-1:ℝ)/20,-1/20,1/20] j := by
  fin_cases j <;>
    norm_num [velocity,drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,input,focus,heldMode,initial,mindActivity,mindTrace,
      assembledDrift]

def rawPath (up high : Bool) (t : ℝ) (j : Fin 3) :=
  rawStateInput (drift 0 up high) input focus (extended 0 up high t) j
def rawVelocity (high : Bool) : Fin 3 → ℝ :=
  if high then ![143/500,143/500,347/500] else ![59/500,59/500,186/500]

theorem rawPath_initial (up high : Bool) (j : Fin 3) :
    rawPath up high 0 j= ![(5:ℝ)/4,5/4,9/4] j := by
  rw [rawPath,extended_initial]
  fin_cases j <;>
    norm_num [rawStateInput,drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,input,focus,heldMode,initial,mindActivity,mindTrace,
      mindValue,mindRelation,Fin.sum_univ_succ]

/-- This tangent differentiates every predictor in the full native path.
Both II writers contribute to the changed normalization pool. -/
theorem rawPath_tangent (up high : Bool) (j : Fin 3) :
    HasDerivAt (fun t ↦ rawPath up high t j) (rawVelocity high j) 0 := by
  have hv := extended_derivative 0 up high
  have hr := hasDerivAt_pi.mp hv (.inr (.inr (.inr (j,()))))
  have hp := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦
    (hasDerivAt_pi.mp hv (.inl (j,k))).mul (hasDerivAt_pi.mp hv (.inr (.inl k))))
  have hh := ((hasDerivAt_const 0 ((drift 0 up high).drive (input j) (focus j) 0)).add hr).add hp
  change HasDerivAt (fun t ↦ (drift 0 up high).drive (input j) (focus j) 0+
    mindTrace (extended 0 up high t) j ()+
      ∑ k,mindRelation (extended 0 up high t) j k*mindActivity (extended 0 up high t) k)
    (0+mindTrace (velocity 0 up high) j ()+
      ∑ k,(mindRelation (velocity 0 up high) j k*mindActivity (extended 0 up high 0) k+
        mindRelation (extended 0 up high 0) j k*mindActivity (velocity 0 up high) k)) 0 at hh
  convert hh using 1
  · funext t
    simp only [rawPath,rawStateInput]
    norm_num [drift,reference,InputProgram.nativeReference,mind,Source.withGain,
      EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
      Nonidentification.data,input,focus,heldMode]
  · simp only [extended_initial,gain_relation_velocity,gain_trace_velocity]
    cases high <;> fin_cases j <;>
      norm_num [rawVelocity,initial,mindRelation,mindActivity,Fin.sum_univ_succ]

def gainInputs (up high : Bool) (t : ℝ) : Fin 3 → ℝ := fun j ↦ max (rawPath up high t j) 0

theorem gainInputs_tangent (up high : Bool) (j : Fin 3) :
    HasDerivAt (fun t ↦ gainInputs up high t j) (rawVelocity high j) 0 := by
  exact positive_clip_derivative (rawPath_tangent up high j) (by
    rw [rawPath_initial]; fin_cases j <;> norm_num)

theorem gainInputs_initial (up high : Bool) : gainInputs up high 0= ![(5:ℝ)/4,5/4,9/4] := by
  funext j
  rw [gainInputs,rawPath_initial]
  fin_cases j <;> norm_num

theorem gain_activity_drift (up high : Bool) (s : State) (j : Fin 3) :
    assembledDrift (drift 0 up high) input focus s (.inr (.inl j))=
      normalizedTarget (1/100) (1/20)
        (fun j ↦ max (rawStateInput (drift 0 up high) input focus s j) 0) j-mindActivity s j := by
  change (drift 0 up high).activity.ν*(_-mindActivity s j)=_
  norm_num [drift,reference,InputProgram.nativeReference,mind,Source.withGain,
    EquationInstance.drift,canonicalPresenceData,RationalMind.toInstance,data,
    Nonidentification.data,assembledInputs,rawInput,rawStateInput,positivePartTransform,
    oneContentDriftData]
  rfl

theorem gain_second_tangent (up : Bool) (j : Fin 3) :
    HasDerivAt (fun t ↦
      assembledDrift (drift 0 up true) input focus (extended 0 up true t) (.inr (.inl j))-
      assembledDrift (drift 0 up false) input focus (extended 0 up false t) (.inr (.inl j)))
        (if j=2 then 2611/1132880 else -1141/1132880) 0 := by
  let f := gainInputs up true
  let g := gainInputs up false
  have h0 : f 0=g 0 := (gainInputs_initial up true).trans (gainInputs_initial up false).symm
  have hp : (0:ℝ)<1/100+∑ k,g 0 k := by
    dsimp only [g];rw [gainInputs_initial];norm_num [Fin.sum_univ_succ]
  have hs := paired_share_tangent f g (rawVelocity true) (rawVelocity false) (1/100)
    (329/500) h0 (gainInputs_tangent up true) (gainInputs_tangent up false) hp.ne'
    (by norm_num [rawVelocity,Fin.sum_univ_succ]) j
  have hpf := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun k _ ↦ gainInputs_tangent up true k)).const_add (1/100)
  have hpg := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun k _ ↦ gainInputs_tangent up false k)).const_add (1/100)
  have hpos (high : Bool) : 0<gainInputs up high 0 j/
      (1/100+∑ k,gainInputs up high 0 k)-1/20 := by
    rw [gainInputs_initial];fin_cases j <;> norm_num [Fin.sum_univ_succ]
  have hcf := (((gainInputs_tangent up true j).div hpf (by
    change 1/100+∑ i,f 0 i≠0;rw [h0];exact hp.ne')).sub_const
    (1/20)).continuousAt
  have hcg := (((gainInputs_tangent up false j).div hpg hp.ne').sub_const (1/20)).continuousAt
  have he : (fun t ↦ normalizedTarget (1/100) (1/20) (f t) j-
      normalizedTarget (1/100) (1/20) (g t) j) =ᶠ[𝓝 0]
      (fun t ↦ f t j/(1/100+∑ k,f t k)-g t j/(1/100+∑ k,g t k)) := by
    filter_upwards [hcf.eventually (Ioi_mem_nhds (hpos true)),
      hcg.eventually (Ioi_mem_nhds (hpos false))] with t ht ht'
    change 0<f t j/(1/100+∑ k,f t k)-1/20 at ht
    change 0<g t j/(1/100+∑ k,g t k)-1/20 at ht'
    dsimp only [normalizedTarget,pool]
    rw [max_eq_left ht.le,max_eq_left ht'.le]
    ring
  have hx := (hasDerivAt_pi.mp (extended_derivative 0 up true) (.inr (.inl j))).sub
    (hasDerivAt_pi.mp (extended_derivative 0 up false) (.inr (.inl j)))
  change HasDerivAt (fun t ↦ mindActivity (extended 0 up true t) j-
    mindActivity (extended 0 up false t) j)
    (mindActivity (velocity 0 up true) j-mindActivity (velocity 0 up false) j) 0 at hx
  simp only [velocity_activity] at hx
  have hh := (hs.congr_of_eventuallyEq he).sub hx
  convert hh using 1
  · funext t
    rw [gain_activity_drift,gain_activity_drift]
    change normalizedTarget (1/100) (1/20) (f t) j-mindActivity (extended 0 up true t) j-
      (normalizedTarget (1/100) (1/20) (g t) j-mindActivity (extended 0 up false t) j)=
      (normalizedTarget (1/100) (1/20) (f t) j-normalizedTarget (1/100) (1/20) (g t) j)-
        (mindActivity (extended 0 up true t) j-mindActivity (extended 0 up false t) j)
    ring
  · dsimp only [f,g]
    rw [gainInputs_initial]
    fin_cases j <;> norm_num [rawVelocity,Fin.sum_univ_succ]

end
end MindFormal.A630EncounterLaws.Opposite
