import MindFormal.Example.A640Settings.Calculus
import MindFormal.Run.A640Settings.GainTangent
import MindFormal.Run.A640Settings.SmoothDriveDerivative
import MindFormal.Tools.A640Settings.SecondSign

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set Filter
open scoped BigOperators NNReal Topology

def gainRef (high : Bool) := reference 0 high (1/10) (by norm_num)
def gainExt (high : Bool) := extended 0 high (1/10) (by norm_num) (by norm_num)
def gainData := (gainRef false).data

theorem gain_high_data : (gainRef true).data={gainData with η:=![2,3]} := by
  norm_num [gainRef,gainData,reference,A595Carried.InputProgram.nativeReference,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData]
  constructor
  · funext b
    fin_cases b <;> norm_num
  · funext u b
    rw [delivery_eq,delivery_eq]

theorem gain_presence (r : Unit → ℝ) : gainData.presence r=r () := by
  norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData]

theorem gain_gradient (r : Unit → ℝ) (hr : 0≤r) : gainData.presenceDerivative r ()=1 := by
  change ((data 0 false).drift (data_admissible 0 false)).presenceDerivative r ()=1
  rw [RationalMind.presenceDerivative_eq _ _ _ hr]
  norm_num [data,A595Carried.Nonidentification.data]

theorem gain_rate : gainData.rate ()=1 := by
  norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData]

theorem gain_tau : gainData.τ ()=1 := by
  norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData]

theorem gain_gamma (s : State) (j : Fin 3) (hr : 0 ≤ mindTrace s j ()) :
    assembledPresenceRate gainData s j-gainData.presence (mindTrace s j)/gainData.τ ()=
      mindActivity s j-2*mindTrace s j () := by
  have hr' : 0 ≤ mindTrace s j := fun _ ↦ hr
  simp only [assembledPresenceRate,Fintype.sum_unique,gain_gradient _ hr',
    gain_presence,gain_tau,one_mul,div_one]
  change gainData.rate ()*(mindActivity s j-mindTrace s j ())-mindTrace s j ()=
    mindActivity s j-2*mindTrace s j ()
  rw [gain_rate]
  ring

theorem gain_initial (high : Bool) : gainExt high 0=(initial 0).val :=
  extended_initial 0 high (1/10) (by norm_num) (by norm_num)

theorem gain_velocity (high : Bool) :
    HasDerivAt (gainExt high) (assembledDrift (gainRef high).data (after 0) (focus 0)
      (gainExt high 0)) 0 := by
  rw [gain_initial]
  exact extended_derivative 0 high (1/10) (by norm_num) (by norm_num)

theorem gain_gamma_derivative (high : Bool) (j : Fin 3) :
    HasDerivAt (fun t ↦ assembledPresenceRate gainData (gainExt high t) j-
      gainData.presence (mindTrace (gainExt high t) j)/gainData.τ ())
      (mindActivity (enteringVelocity 0 high (1/10) (by norm_num)) j-
        2*mindTrace (enteringVelocity 0 high (1/10) (by norm_num)) j ()) 0 := by
  have hv := extended_derivative 0 high (1/10) (by norm_num) (by norm_num)
  have hx := hasDerivAt_pi.mp hv (.inr (.inl j))
  have hr := hasDerivAt_pi.mp hv (.inr (.inr (.inr (j,()))))
  have hp : 0 < mindTrace (gainExt high 0) j () := by
    rw [gain_initial]
    fin_cases j <;> norm_num [initial,mindTrace]
  have he := hr.continuousAt.eventually (Ioi_mem_nhds hp)
  apply (hx.sub (hr.const_mul 2)).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact gain_gamma _ j ht.le

def gainSum : (Unit → Fin 2 → ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 ↦ ℝ) 0)+
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 ↦ ℝ) 1)).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Unit ↦ Fin 2 → ℝ) ())

theorem gain_function : gainData.gain=PageFamily.gain 1 := by
  norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    smoothDriveInstance,EquationInstance.drift,canonicalPresenceData]

theorem gain_smooth : HasFDerivAt gainData.gain ((4/25:ℝ) • gainSum)
    (fun _ : Unit ↦ ![(1:ℝ),1/2]) := by
  have hs := gainSum.hasFDerivAt (x:=fun _ : Unit ↦ ![(1:ℝ),1/2])
  have hr := (Saturation.ratio_deriv (x:=gainSum (fun _ : Unit ↦ ![(1:ℝ),1/2]))
    (by norm_num [gainSum])).comp_hasFDerivAt
    (fun _ : Unit ↦ ![(1:ℝ),1/2]) hs
  rw [gain_function]
  convert (hasFDerivAt_const (1:ℝ) (fun _ : Unit ↦ ![(1:ℝ),1/2])).add hr using 1
  · ext z
    simp [PageFamily.gain,gainSum]
  · norm_num [gainSum]

theorem gain_reward (b : Fin 2) : gainData.reward (after 0) b= ![(1:ℝ),1/2] b := by
  change (mind 0 false 1 (1/10)).delivery (fun i ↦ after 0 i.val) b=_
  rw [delivery_eq]
  fin_cases b <;> norm_num [after]

theorem gain_response (v : Fin 2 → ℝ) : gainData.response v=v := by
  funext b
  fin_cases b <;>
    norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData,Fin.sum_univ_succ]

theorem gain_Q : forecastGrowth gainData (initial 0).val= -3/8 := by
  unfold forecastGrowth
  simp only [gain_presence]
  have hg (j : Fin 3) := gain_gamma (initial 0).val j (by
    fin_cases j <;> norm_num [initial,mindTrace])
  simp only [gain_presence] at hg
  simp only [hg]
  norm_num [initial,mindTrace,mindActivity,Fin.sum_univ_succ]

theorem gain_eta (b : Fin 2) : gainData.η b= ![(1:ℝ),3] b := by
  fin_cases b <;>
    norm_num [gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData]

def gainGamma (high : Bool) (j : Fin 3) : ℝ :=
  mindActivity (enteringVelocity 0 high (1/10) (by norm_num)) j-
    2*mindTrace (enteringVelocity 0 high (1/10) (by norm_num)) j ()

theorem gain_smooth_reward : HasFDerivAt gainData.gain ((4/25:ℝ) • gainSum)
    (fun _ : Unit ↦ fun b ↦ gainData.reward (after 0) b) := by
  have he : (fun _ : Unit ↦ fun b ↦ gainData.reward (after 0) b)=
      (fun _ : Unit ↦ ![(1:ℝ),1/2]) := by funext a b;exact gain_reward b
  rw [he]
  exact gain_smooth

/-- The nonconstant full shared gain has these derivatives along the two
complete native references. Both delivered elements and their unequal rates
are retained. -/
theorem gain_derivative (high : Bool) :
    HasDerivAt (fun t ↦ gainData.gain (fun a b ↦
      |assembledResidual gainData (after 0) (gainExt high t) a b|))
      (if high then -21/100 else -3/20) 0 := by
  let η : Fin 2 → ℝ := if high then ![2,3] else gainData.η
  let d := {gainData with η:=η}
  have he : (gainRef high).data=d := by
    cases high
    · rfl
    · exact gain_high_data
  have hv : HasDerivAt (gainExt high)
      (assembledDrift d (after 0) (focus 0) (gainExt high 0)) 0 := by
    rw [← he]
    exact gain_velocity high
  have hzero : ∀ j b a,mindValue (gainExt high 0) j b a=0 := by
    intro j b a
    rw [gain_initial]
    rfl
  have hk (b : Fin 2) : d.response (d.reward (after 0)) b=d.reward (after 0) b := by
    exact congrFun (gain_response (gainData.reward (after 0))) b
  have hK (b : Fin 2) : 0<d.reward (after 0) b := by
    change 0<gainData.reward (after 0) b
    rw [gain_reward]
    fin_cases b <;> norm_num
  have ht := full_gain_tangent d (fun _ ↦ after 0) (fun _ ↦ focus 0) (gainExt high)
    (fun _ ↦ 0) (gainGamma high) hv hzero hk hK
    (fun b ↦ hasDerivAt_const 0 (d.reward (after 0) b))
    (gain_gamma_derivative high) ((4/25:ℝ) • gainSum) gain_smooth_reward
  convert ht using 1
  · rfl
  · change _=((4/25:ℝ) • gainSum) (fun _ b ↦
      0+η b*gainData.reward (after 0) b*forecastGrowth gainData (gainExt high 0))
    rw [gain_initial,gain_Q]
    cases high <;> norm_num [η,gainSum,gain_eta,gain_reward]

theorem gain_bracket_initial :
    A641Practice.fullRelationBracket gainData (after 0) (focus 0) (initial 0).val 0 1=5/32 := by
  norm_num [A641Practice.fullRelationBracket,gainData,gainRef,reference,
    A595Carried.InputProgram.nativeReference,mind,A595Carried.Source.withOutput,
    A595Carried.Source.withAttention,A595Carried.Source.withGain,smoothDriveInstance,data,
    A595Carried.Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,
    canonicalPresenceData,initial,mindActivity,mindTrace,mindRelation,mindValue,
    smoothDrive,smoothMagnitude,squaredBank,after,focus,heldMode,focusIndex,Fin.sum_univ_succ]

/-- The complete II drift gap has negative first derivative; its integral
is the negative quadratic relation gap of MS1.4. -/
theorem gain_writer_tangent : HasDerivAt (fun t ↦
    assembledDrift (gainRef true).data (after 0) (focus 0) (gainExt true t) (.inl (0,1))-
    assembledDrift gainData (after 0) (focus 0) (gainExt false t) (.inl (0,1))) (-3/320) 0 := by
  have h0 : gainExt true 0=gainExt false 0 := (gain_initial true).trans (gain_initial false).symm
  have hv : ∀ j b a,mindValue (gainExt false 0) j b a=0 := by
    intro j b a;rw [gain_initial];rfl
  have hh : HasDerivAt (gainExt true)
      (assembledDrift {gainData with η:=![2,3]} (after 0) (focus 0) (gainExt true 0)) 0 := by
    rw [← gain_high_data]
    exact gain_velocity true
  obtain ⟨J',hJhi,hJlo⟩ := common_bracket_tangent gainData ![2,3]
    (fun _ ↦ after 0) (fun _ ↦ focus 0) 0 0 (gainExt true) (gainExt false) h0 hv hh
    (gain_velocity false) (hasDerivAt_const _ _) (hasDerivAt_const _ _) 0 1
    inputPulseDerivative (smoothDrive_hasFDerivAt_zero _ _)
    (ContinuousLinearMap.proj ()) (by
      change HasFDerivAt gainData.presence (ContinuousLinearMap.proj ()) _
      have he : gainData.presence=(fun r ↦ r ()) := funext gain_presence
      rw [he]
      exact (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt)
  have ht := full_writer_second_difference _ _ _ _ _ _ J'
    (gain_derivative true) (gain_derivative false) hJhi hJlo
    (by rw [h0]) (by rw [h0])
  rw [gain_initial,gain_bracket_initial] at ht
  norm_num at ht
  rw [gain_high_data]
  convert ht using 1
  · ext t
    dsimp only [assembledDrift,Sum.elim_inl,A641Practice.fullRelationBracket,
      assembledResidual,assembledPresenceRate]
    ring
  · norm_num

end
end MindFormal.A640Settings.Native
