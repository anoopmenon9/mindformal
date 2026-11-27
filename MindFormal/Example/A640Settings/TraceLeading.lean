import MindFormal.Example.A640Settings.Calculus
import MindFormal.Run.A640Settings.SmoothDriveDerivative
import MindFormal.Run.A640Settings.TraceActivityTangent
import MindFormal.Tools.A640Settings.SecondSign

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set
open scoped BigOperators NNReal Topology

def traceMode (fresh : Bool) : Fin 3 := if fresh then 2 else 1

theorem trace_high_data (fresh : Bool) (a : ℝ) (ha : 0≤a) :
    (reference (traceMode fresh) true a ha).data=
      {(reference (traceMode fresh) false a ha).data with rate:=fun _ ↦ 1/2} := by
  cases fresh <;>
    norm_num [traceMode,reference,A595Carried.InputProgram.nativeReference,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData]
  all_goals
    funext u b
    rw [delivery_eq,delivery_eq]

theorem trace_residue (fresh : Bool) (a : ℝ) (ha : 0≤a) :
    (reference (traceMode fresh) false a ha).data.residue=fun r ↦ r () := by
  cases fresh <;> funext r <;>
    norm_num [reference,A595Carried.InputProgram.nativeReference,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData,traceMode]

theorem trace_raw_initial (fresh : Bool) (a : ℝ) (ha : 0≤a) :
    ∀ j,rawStateInput (reference (traceMode fresh) false a ha).data
      (after (traceMode fresh)) (focus (traceMode fresh)) (initial (traceMode fresh)).val j=
        if fresh then 5/4 else ![3/4,5/4,5/2] j := by
  intro j
  cases fresh <;> fin_cases j <;>
    norm_num [rawStateInput,reference,A595Carried.InputProgram.nativeReference,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData,traceMode,smoothDrive,smoothMagnitude,squaredBank,
      after,focus,heldMode,focusIndex,initial,mindValue,mindTrace,mindRelation,mindActivity]

theorem trace_inputs_initial (fresh : Bool) (a : ℝ) (ha : 0≤a) :
    assembledInputs (reference (traceMode fresh) false a ha).data
      (after (traceMode fresh)) (focus (traceMode fresh)) (initial (traceMode fresh)).val=
        if fresh then (fun _ ↦ 5/4) else ![3/4,5/4,5/2] := by
  funext j
  have h := trace_raw_initial fresh a ha j
  change max (rawStateInput _ _ _ _ j) 0=_
  rw [h]
  cases fresh <;> fin_cases j <;> norm_num

/-- These are the full entering acceleration gaps of the native smooth
mode references. The entire learning bank has its actual first velocity;
only its common entering value is zero. -/
theorem trace_drift_tangent (fresh : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) (j : Fin 3) :
    let mode := traceMode fresh
    let hi := extended mode true a ha ha1
    let lo := extended mode false a ha ha1
    HasDerivAt (fun t ↦
      assembledDrift (reference mode true a ha).data (after mode) (focus mode) (hi t) (.inr (.inl j))-
      assembledDrift (reference mode false a ha).data (after mode) (focus mode) (lo t) (.inr (.inl j)))
      (if fresh then (if j=0 then -21/361 else 15/722)
        else ![57/484,-15/484,-15/242] j) 0 := by
  dsimp only
  let mode := traceMode fresh
  let d := (reference mode false a ha).data
  let hi := extended mode true a ha ha1
  let lo := extended mode false a ha ha1
  have hhi0 : hi 0=(initial mode).val := extended_initial mode true a ha ha1
  have hlo0 : lo 0=(initial mode).val := extended_initial mode false a ha ha1
  have h0 : hi 0=lo 0 := hhi0.trans hlo0.symm
  have hv : ∀ i b l,mindValue (lo 0) i b l=0 := by
    intro i b l
    rw [hlo0]
    rfl
  have hh : HasDerivAt hi (assembledDrift {d with rate:=fun _ ↦ 1/2}
      (after mode) (focus mode) (hi 0)) 0 := by
    rw [hhi0]
    dsimp only [d,mode]
    rw [← trace_high_data fresh a ha]
    exact extended_derivative mode true a ha ha1
  have hl : HasDerivAt lo (assembledDrift d (after mode) (focus mode) (lo 0)) 0 := by
    rw [hlo0]
    exact extended_derivative mode false a ha ha1
  have hraw : ∀ k,0<rawStateInput d (after mode) (focus mode) (lo 0) k := by
    intro k
    rw [hlo0]
    change 0<rawStateInput (reference (traceMode fresh) false a ha).data
      (after (traceMode fresh)) (focus (traceMode fresh)) (initial (traceMode fresh)).val k
    rw [trace_raw_initial]
    cases fresh <;> fin_cases k <;> norm_num
  have hother : ∀ k : Fin 3,k≠0 → mindActivity (lo 0) k=mindTrace (lo 0) k () := by
    intro k hk
    rw [hlo0]
    cases fresh <;> fin_cases k <;> simp_all [mode,traceMode,initial,mindActivity,mindTrace]
  have hbranch : 0<assembledInputs d (after mode) (focus mode) (lo 0) j /
      pool d.activity.σ (assembledInputs d (after mode) (focus mode) (lo 0))-d.activity.g := by
    rw [hlo0]
    dsimp only [d,mode]
    rw [trace_inputs_initial]
    cases fresh <;> fin_cases j <;> norm_num [d,mode,pool,reference,
      A595Carried.InputProgram.nativeReference,mind,A595Carried.Source.withOutput,
      A595Carried.Source.withAttention,A595Carried.Source.withGain,smoothDriveInstance,data,
      A595Carried.Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,canonicalPresenceData,
      Fin.sum_univ_succ]
  have ht := trace_activity_drift_tangent d (1/2) 1 (fun _ ↦ after mode) (fun _ ↦ focus mode)
    0 0 hi lo h0 hv hh hl (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (by simpa only [one_mul] using trace_residue fresh a ha)
    (fun _ ↦ inputPulseDerivative) (fun k ↦ smoothDrive_hasFDerivAt_zero _ _)
    (fun _ ↦ rfl) hraw 0 hother j hbranch
  rw [← trace_high_data fresh a ha] at ht
  convert ht using 1
  rw [hlo0]
  dsimp only [d,mode]
  rw [trace_inputs_initial]
  cases fresh <;> fin_cases j <;> norm_num [d,mode,traceMode,pool,reference,
    A595Carried.InputProgram.nativeReference,mind,A595Carried.Source.withOutput,
    A595Carried.Source.withAttention,A595Carried.Source.withGain,smoothDriveInstance,data,
    A595Carried.Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,canonicalPresenceData,
    initial,mindActivity,mindTrace,Fin.sum_univ_succ]

/-- Finite strict comparisons of the actual zero-driver native references,
including their first focus and action and the causal changed input. -/
theorem trace_reference_gap (fresh : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) :
    ∃ h,0<h ∧ h<(shortHorizon:ℝ) ∧ ∀ t∈Ioc 0 h,
      (if fresh then -1 else 1)*
        (mindActivity ((reference (traceMode fresh) true a ha).state t) 0-
          mindActivity ((reference (traceMode fresh) false a ha).state t) 0)>0 := by
  let mode := traceMode fresh
  let s : ℝ := if fresh then -1 else 1
  let hi := extended mode true a ha ha1
  let lo := extended mode false a ha ha1
  let Rhi := modeReference mode true a ha ha1
  let Rlo := modeReference mode false a ha ha1
  let F := fun t : ℝ ↦ s*(mindActivity (Rhi.path.IccExtend shortHorizon.coe_nonneg t) 0-
    mindActivity (Rlo.path.IccExtend shortHorizon.coe_nonneg t) 0)
  let G := fun t : ℝ ↦ s*(
    assembledDrift (reference mode true a ha).data (after mode) (focus mode) (hi t) (.inr (.inl 0))-
    assembledDrift (reference mode false a ha).data (after mode) (focus mode) (lo t) (.inr (.inl 0)))
  have hF : Continuous F := by unfold F mindActivity;fun_prop
  have hF0 : F 0=0 := by
    dsimp only [F,Rhi,Rlo]
    rw [mode_reference_initial,mode_reference_initial,sub_self,mul_zero]
  have hfg : ∀ t∈Ioo (0:ℝ) shortHorizon,HasDerivAt F (G t) t := by
    intro t ht
    have hh := hasDerivAt_pi.mp (native_derivative_interior mode true a ha ha1 ht) (.inr (.inl 0))
    have hl := hasDerivAt_pi.mp (native_derivative_interior mode false a ha ha1 ht) (.inr (.inl 0))
    have hehi : hi t=Rhi.path.IccExtend shortHorizon.coe_nonneg t :=
      tangentExtension_nonnegative _ _ ht.1.le
    have helo : lo t=Rlo.path.IccExtend shortHorizon.coe_nonneg t :=
      tangentExtension_nonnegative _ _ ht.1.le
    dsimp only [F,G]
    rw [hehi,helo]
    exact (hh.sub hl).const_mul s
  have hgt := (trace_drift_tangent fresh a ha ha1 0).const_mul s
  have hg0 : G 0=0 := by
    dsimp only [G,hi,lo]
    rw [extended_initial,extended_initial,trace_high_data]
    change s*(assembledDrift (reference mode false a ha).data (after mode) (focus mode)
      (initial mode).val (.inr (.inl 0))-
      assembledDrift (reference mode false a ha).data (after mode) (focus mode)
        (initial mode).val (.inr (.inl 0)))=0
    rw [sub_self,mul_zero]
  have hc : 0<s*(if fresh then (if (0:Fin 3)=0 then -21/361 else 15/722)
      else ![57/484,-15/484,-15/242] (0:Fin 3)) := by cases fresh <;> norm_num [s]
  obtain ⟨h,hh,hhH,hgap⟩ := second_sign_positive (by change (0:ℝ)<1/2;norm_num)
    hF.continuousOn hF0 hfg hgt hg0 hc
  refine ⟨h,hh,hhH,fun t ht ↦ ?_⟩
  have hp := hgap t ht
  dsimp only [F,Rhi,Rlo] at hp
  rw [mode_reference_state _ _ _ _ _ t ⟨ht.1.le,ht.2.trans hhH.le⟩,
    mode_reference_state _ _ _ _ _ t ⟨ht.1.le,ht.2.trans hhH.le⟩] at hp
  exact hp

/-- The old goal is falling in both references, but remains positive on
a finite right interval. Thus the separating midpoint is a legitimate
common awareness bar below its entering activity. -/
theorem old_goal_declining (high : Bool) :
    ∃ h>0,∀ t∈Ioo 0 h,
      0 < mindActivity (extended 1 high (1/10) (by norm_num) (by norm_num) t) 0 ∧
      mindActivity (extended 1 high (1/10) (by norm_num) (by norm_num) t) 0<1/4 := by
  let F := fun t ↦ mindActivity (extended 1 high (1/10) (by norm_num) (by norm_num) t) 0
  have h0 : F 0=1/4 := by
    dsimp only [F]
    rw [extended_initial]
    norm_num [initial,mindActivity]
  have hd : HasDerivAt F (-47/220) 0 := by
    have hh := hasDerivAt_pi.mp (extended_derivative 1 high (1/10) (by norm_num) (by norm_num))
      (.inr (.inl 0))
    convert hh using 1
    · rfl
    · norm_num [enteringVelocity,assembledDrift,normalizedTarget,positivePartTransform,
        assembledInputs,rawStateInput,pool,
        reference,A595Carried.InputProgram.nativeReference,mind,A595Carried.Source.withOutput,
        A595Carried.Source.withAttention,A595Carried.Source.withGain,smoothDriveInstance,data,
        A595Carried.Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,
        canonicalPresenceData,initial,mindActivity,mindTrace,mindRelation,mindValue,
        smoothDrive,smoothMagnitude,squaredBank,after,focus,heldMode,focusIndex,Fin.sum_univ_succ,
        oneContentDriftData,rawInput]
  obtain ⟨s,hs,hdown⟩ := positive_after_zero ((hasDerivAt_const 0 (1/4:ℝ)).sub hd)
    (by change (1/4:ℝ)-F 0=0;rw [h0,sub_self]) (by norm_num)
  have he := hd.continuousAt.eventually (Ioi_mem_nhds (by rw [h0];norm_num : 0<F 0))
  obtain ⟨k,hk,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.filter_mono nhdsWithin_le_nhds)
  refine ⟨min s k,lt_min hs hk,fun t ht ↦ ?_⟩
  exact ⟨hpos ⟨ht.1,ht.2.trans_le (min_le_right s k)⟩,
    by
      have hh := hdown t ⟨ht.1,ht.2.trans_le (min_le_left s k)⟩
      change 0<(1/4:ℝ)-F t at hh
      change F t<1/4
      linarith⟩

end
end MindFormal.A640Settings.Native
