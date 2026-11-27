import MindFormal.Chapters.Ch11.OrderMotion
import MindFormal.Chapters.Ch11.OrderDose
import MindFormal.Example.PageOrderRead
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! A use-condition counterexample with acquired, rather than assigned, banks.
The query probe changes only current activities. All relations, traces and
values are those attained by the existing two-order teaching histories.
This is a pointwise preparation test, not a new run or an oral-interview
prediction. Cue 0 and response 1 may denote an already understood premise
and a single complete conclusion-and-premise-reason utterance (§1's explicit
single-utterance convention). The teaching histories need no copying port. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal BigOperators

/-- The same represented use question tests either acquired bank. -/
def useProbe (z : PhysicalState 2 2 Unit Unit) : PhysicalState 2 2 Unit Unit where
  val := fun c ↦ match c with
    | .inr (.inl i) => if i=0 then 1/2 else 0
    | _ => z.val c
  property := by
    constructor
    · intro i
      change 0 ≤ if i=0 then (1/2 : ℝ) else 0
      split_ifs <;> norm_num
    · exact z.property.2

theorem probe_relation (z : PhysicalState 2 2 Unit Unit) (i j : Fin 2) :
    mindRelation (useProbe z).val i j=mindRelation z.val i j := rfl

theorem probe_trace (z : PhysicalState 2 2 Unit Unit) (i : Fin 2) :
    mindTrace (useProbe z).val i ()=mindTrace z.val i () := rfl

theorem probe_value (z : PhysicalState 2 2 Unit Unit) (i : Fin 2) (b : Fin 2) :
    mindValue (useProbe z).val i b=mindValue z.val i b := rfl

/-- The complete normalized target is tested, including its complete pool,
value reads and every learned row entry. No bank entry is reset. -/
def useTarget (z : PhysicalState 2 2 Unit Unit) : ℝ :=
  normalizedTarget parameters.activity.σ parameters.activity.g
    (assembledInputs (canonicalPresenceData (mind parameters).drift)
      (roleCueInput parameters 0) 0 (useProbe z).val) 1

/-- The uniform target component of §3's use condition on a declared
physical enclosure. Every relation may move by the paid positive error allowance; every current
value and native binary pulse is allowed;
all learned row entries are retained, and the entire normalized pool is read.
This is a predicate on an acquired preparation, not a certificate interface. -/
def uniformUse (bank : PhysicalState 2 2 Unit Unit) : Prop :=
  ∀ z : PhysicalState 2 2 Unit Unit,
    (∀ i j,|mindRelation z.val i j-mindRelation bank.val i j| ≤ error) →
    (∀ i,mindActivity z.val i ≤ 1) →
    (∀ i,mindTrace z.val i () ≤ 1) →
    roleCueActivity parameters 1 queryCap 0 ≤ mindActivity z.val 0 →
    ∀ u q : Fin 2 → ℝ,0 ≤ u →
      (∀ i,|u i-roleCueInput parameters 0 i| ≤ parameters.a) →
      (∀ i,q i ∈ ({0,1} : Set ℝ)) →
      2*parameters.action < normalizedTarget parameters.activity.σ parameters.activity.g
        (assembledInputs (canonicalPresenceData (mind parameters).drift) u q z.val) 1

/-- The acquired full row, rather than a schooling label or one displayed
probe score, gives the uniform condition on every state/input in that domain. -/
theorem uniformUse_of_acquired (bank : PhysicalState 2 2 Unit Unit)
    (hW : ∀ i j,|mindRelation bank.val i j| ≤ relationCap)
    (hcue : learnedDose-error ≤ mindRelation bank.val 1 0)
    (hrow : ∀ j,j≠0 → -error ≤ mindRelation bank.val 1 j) : uniformUse bank := by
  intro z hbank hx hr hxcue u q hu hret hq
  have hcap : ∀ i j,|mindRelation z.val i j| ≤ queryCap := by
    intro i j
    have ha := abs_le.mp (hbank i j)
    have hb := abs_le.mp (hW i j)
    have he := acquisition_numbers.2.1
    have hroom : relationCap+error ≤ queryCap := by
      norm_num [relationCap,queryCap] at ⊢
      linarith
    apply (abs_le.mpr (show -(relationCap+error) ≤ mindRelation z.val i j ∧
        mindRelation z.val i j ≤ relationCap+error from ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩)).trans hroom
  have hrow' (j : Fin 2) (hj : j≠0) : -(2*error) ≤ mindRelation z.val 1 j := by
    have hh := (abs_le.mp (hbank 1 j)).1
    linarith [hrow j hj]
  have hcue' : learnedDose-2*error ≤ mindRelation z.val 1 0 := by
    have hh := (abs_le.mp (hbank 1 0)).1
    linarith
  have herr : 2*error ≤ learnedDose := by
    have hh := acquisition_numbers.2.1
    norm_num [learnedDose,parameters,PageRole.parameters] at ⊢
    linarith
  have hc := role_right_target_lower parameters z.val u q 1 0
    (X := 1) (Q := queryCap) (w := learnedDose) (Δ := 2*error) (b := 0)
    z.property hx hr hcap hu hret hq herr
    (mul_nonneg (by norm_num) acquisition_numbers.1) hcue' hrow' hxcue
  have hmargin : 2*parameters.action <
      roleRightTarget parameters 1 queryCap learnedDose (2*error) 0 := by
    norm_num [roleRightTarget,roleCueActivity,roleCueTarget,roleRawError,
      learnedDose,error,roleLinkError,roleActivityError,roleTargetError,roleLoss,
      parameters,PageRole.parameters,relationCap,queryCap,noiseLevel,trainEnd]
  exact hmargin.trans_le hc

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B)
local notation "P" => parameters

/-- Equal amounts of actual teaching admit both a passing and a failing
use preparation. The banks are acquired by full II/III/D4 with native focus,
command returns, unequal value rates and nonconstant gain. The quantified
ground is the original existing experiment's ground; no new case is built. -/
theorem acquired_use_margin (forward : Bool) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-12*Real.exp (-125000) ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        ((if forward then uniformUse
          (((experimentWorld P B hB horizon (world forward B)).supportHistory ω).realPath trainEnd)
        else ¬ uniformUse
          (((experimentWorld P B hB horizon (world forward B)).supportHistory ω).realPath trainEnd)) ∧
        (if forward then 2*(P).action < useTarget
          (((experimentWorld P B hB horizon (world forward B)).supportHistory ω).realPath trainEnd)
        else useTarget
          (((experimentWorld P B hB horizon (world forward B)).supportHistory ω).realPath trainEnd)
            < (P).action)) ∧
        actualGain ((experimentWorld P B hB horizon (world forward B)).supportHistory ω) 0=(P).m ∧
        ∃ t ∈ Ioc (0 : ℝ) 1,(P).m < actualGain
          ((experimentWorld P B hB horizon (world forward B)).supportHistory ω) t := by
  have := B.probability
  let W := world forward B
  let E := experimentWorld P B hB horizon W
  let bad := E.ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) horizon
  have hp := prefix_on_noise B hB forward
  have hn := billed_driver P B hB horizon W noiseLevel
  have hm := motion_on_noise B hB forward
  have hprop : ∀ᵐ ω ∂B.μ,ω ∉ bad → ω ∈ (univ : Set Ω) →
      ((if forward then uniformUse ((E.supportHistory ω).realPath trainEnd)
        else ¬ uniformUse ((E.supportHistory ω).realPath trainEnd)) ∧
       (if forward then 2*(P).action < useTarget ((E.supportHistory ω).realPath trainEnd)
        else useTarget ((E.supportHistory ω).realPath trainEnd) < (P).action)) ∧
      actualGain (E.supportHistory ω) 0=(P).m ∧
        ∃ t ∈ Ioc (0 : ℝ) 1,(P).m < actualGain (E.supportHistory ω) t := by
    filter_upwards [hp,hn,hm] with ω hp hn hm hbad _
    refine ⟨?_,(hm hbad).2.2.2.2⟩
    have ht : (trainEnd : ℝ) ∈ Icc (0 : ℝ) trainEnd := ⟨trainEnd.coe_nonneg,le_rfl⟩
    have hTH : (trainEnd : ℝ) ≤ horizon := by norm_num [horizon,trainEnd,queryLength]
    let z := (E.supportHistory ω).realPath trainEnd
    have hc := hp hbad trainEnd ht
    have hcaps := role_activity_trace_caps P B hB horizon W ω
      (by norm_num [noiseLevel] : 0 ≤ noiseLevel)
      acquisition_numbers.2.2.2.le
      (fun s hs i ↦ hn hbad s ⟨hs.1,hs.2.trans hTH⟩ (.inr i))
    have htrace (i : Fin 2) : mindTrace (useProbe z).val i () ≤ 1 :=
      (hcaps trainEnd ht i).2.2
    have hactivity (i : Fin 2) : mindActivity (useProbe z).val i ≤ 1 := by
      change (if i=0 then (1/2 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    have hW (i j : Fin 2) : |mindRelation (useProbe z).val i j| ≤ relationCap :=
      (hc.1 i j).le
    have hu : 0 ≤ roleCueInput P 0 := by
      intro i
      unfold roleCueInput
      split_ifs
      · exact (P).activity.σ_pos.le
      · rfl
    cases forward
    · have hw : |mindRelation (useProbe z).val 1 0| ≤ error := by
        change |mindRelation (((experimentWorld parameters B hB horizon (world false B)).supportHistory ω).state trainEnd) 1 0| ≤ error
        simpa only [reverse_dose B hB ω,sub_zero] using hc.2 1 0
      have hh := reverse_target_upper (useProbe z).val (roleCueInput P 0) 0
        acquisition_numbers.1 (useProbe z).property
        (hactivity 0) (by change (0 : ℝ) ≤ 0; rfl) (htrace 1) hw
        ((hW 1 1).trans (by norm_num [relationCap,queryCap])) hu
        (by norm_num [roleCueInput]; exact (P).a_pos.le)
        (by simp)
      have he : error+5*(P).a < (P).action := by
        have hh := acquisition_numbers.2.1
        norm_num [parameters,PageRole.parameters] at hh ⊢
        linarith
      have hh' : useTarget z < (P).action := by
        have hupp : useTarget z ≤ error+5*(P).a := by
          simpa only [useTarget,mul_zero,zero_add] using hh
        exact hupp.trans_lt he
      refine ⟨?_,hh'⟩
      intro huni
      have h := huni (useProbe z) (fun i j ↦ by
          change |mindRelation z.val i j-mindRelation z.val i j| ≤ error
          simpa only [sub_self,abs_zero] using acquisition_numbers.1) hactivity htrace
        (by norm_num [roleCueActivity,roleCueTarget,roleRawError,parameters,
          PageRole.parameters,queryCap,useProbe,mindActivity])
        (roleCueInput P 0) 0 hu
        (fun _ ↦ by simpa only [sub_self,abs_zero] using (P).a_pos.le)
        (fun _ ↦ by simp)
      change 2*(P).action < useTarget z at h
      have ha : 0 < (P).action := by norm_num [parameters]
      linarith
    · have hd := forward_dose B hB ω
      have hcue : learnedDose-error ≤ mindRelation (useProbe z).val 1 0 := by
        have hh := (abs_le.mp (hc.2 1 0)).1
        change _ ≤ mindRelation (useProbe z).val 1 0- _ at hh
        linarith
      have hrow (j : Fin 2) (_ : j≠0) : -error ≤ mindRelation (useProbe z).val 1 j := by
        have hdose := (role_dose_bounds P B hB horizon W ω cut (inputJump true)
          (targetJump true) trainEnd.coe_nonneg
          (by norm_num [parameters,PageRole.parameters] : 1-(P).activity.g ≤ (1 : ℝ))
          (fun s _ i ↦ display_bounds true s i)
          (fun s _ i ↦ congrFun (display_model true s) i) 1 j).1
        have hh := (abs_le.mp (hc.2 1 j)).1
        change _ ≤ mindRelation (useProbe z).val 1 j- _ at hh
        linarith
      have huni : uniformUse z := uniformUse_of_acquired z hW hcue hrow
      have htgt := huni (useProbe z) (fun i j ↦ by
          change |mindRelation z.val i j-mindRelation z.val i j| ≤ error
          simpa only [sub_self,abs_zero] using acquisition_numbers.1) hactivity htrace
        (by norm_num [roleCueActivity,roleCueTarget,roleRawError,parameters,
          PageRole.parameters,queryCap,useProbe,mindActivity])
        (roleCueInput P 0) 0 hu
        (fun _ ↦ by simpa only [sub_self,abs_zero] using (P).a_pos.le)
        (fun _ ↦ by simp)
      exact ⟨huni,htgt⟩
  obtain ⟨good,hgm,hgp,hg⟩ := certified_event B.μ bad univ _
    (noise_price B hB forward) (by simp : B.μ.real (univ : Set Ω)ᶜ ≤ (0 : ℝ)) hprop
  exact ⟨good,hgm,by simpa using hgp,hg⟩

/-- A common schooling annotation cannot imply the uniform use margin:
these are two actually acquired banks after equal displayed practice, and
not two freely assigned relation matrices. The same represented cue tests
both retained banks. A single failing item already refutes uniform use. -/
theorem acquired_use_pair :
    (∀ forward : Bool,(∀ i : Fin 2,∃! k : Bool,atom forward k=i) ∧
      (∀ k,pulseEnd k-pulseStart k=1) ∧
      (∑ k : Bool,(pulseEnd k-pulseStart k) • (P).κ (vector forward k))=![2,4]) ∧
    ∃ ωforward ωreverse : Ω,
      uniformUse
        (((experimentWorld P B hB horizon (world true B)).supportHistory ωforward).realPath trainEnd) ∧
      ¬ uniformUse
        (((experimentWorld P B hB horizon (world false B)).supportHistory ωreverse).realPath trainEnd) ∧
      2*(P).action < useTarget
        (((experimentWorld P B hB horizon (world true B)).supportHistory ωforward).realPath trainEnd) ∧
      useTarget
        (((experimentWorld P B hB horizon (world false B)).supportHistory ωreverse).realPath trainEnd)
          < (P).action ∧
      (actualGain ((experimentWorld P B hB horizon (world true B)).supportHistory ωforward) 0=(P).m ∧
        ∃ t ∈ Ioc (0 : ℝ) 1,(P).m < actualGain
          ((experimentWorld P B hB horizon (world true B)).supportHistory ωforward) t) ∧
      (actualGain ((experimentWorld P B hB horizon (world false B)).supportHistory ωreverse) 0=(P).m ∧
        ∃ t ∈ Ioc (0 : ℝ) 1,(P).m < actualGain
          ((experimentWorld P B hB horizon (world false B)).supportHistory ωreverse) t) := by
  obtain ⟨gf,_,hf,hfprop⟩ := acquired_use_margin B hB true
  obtain ⟨gr,_,hr,hrprop⟩ := acquired_use_margin B hB false
  have he : Real.exp (-(125000 : ℝ)) < 1/10^30 := PageRole.exp_large (by norm_num)
  have hprice : 12*Real.exp (-(125000 : ℝ)) < 1 := by linarith
  have hnonempty (s : Set Ω) (hs : 1-12*Real.exp (-125000) ≤ B.μ.real s) : s.Nonempty := by
    by_contra hn
    have hz : s=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hz,measureReal_empty] at hs
    linarith
  obtain ⟨ωf,hωf⟩ := hnonempty gf hf
  obtain ⟨ωr,hωr⟩ := hnonempty gr hr
  have hff := hfprop ωf hωf
  have hrr := hrprop ωr hωr
  exact ⟨same_totals,ωf,ωr,hff.1.1,hrr.1.1,hff.1.2,hrr.1.2,hff.2,hrr.2⟩

/-- The annotation is common primitive information; the distinguishing
fact is the actual acquisition pair proved above, not annotation blindness.
Schooling may encode duration, credential or any other common description. -/
theorem schooling_not_uniform_use {Schooling : Type*} (school : Schooling) :
    ∃ history : Bool → Ω,
      (fun _ : Bool ↦ school) true=(fun _ : Bool ↦ school) false ∧
      (∀ forward : Bool,(∀ i : Fin 2,∃! k : Bool,atom forward k=i) ∧
        (∀ k,pulseEnd k-pulseStart k=1) ∧
        (∑ k : Bool,(pulseEnd k-pulseStart k) • (P).κ (vector forward k))=![2,4]) ∧
      uniformUse
        (((experimentWorld P B hB horizon (world true B)).supportHistory (history true)).realPath trainEnd) ∧
      ¬ uniformUse
        (((experimentWorld P B hB horizon (world false B)).supportHistory (history false)).realPath trainEnd) := by
  obtain ⟨ht,ωf,ωr,hf,hr,_⟩ := acquired_use_pair B hB
  exact ⟨(fun forward ↦ if forward then ωf else ωr),rfl,ht,hf,hr⟩

end
end MindFormal.PageOrder
