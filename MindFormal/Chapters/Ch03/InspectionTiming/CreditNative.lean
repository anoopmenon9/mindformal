import MindFormal.Example.InspectionTiming.CreditValues
import MindFormal.Chapters.Ch03.InspectionTiming.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Native successful and unsuccessful finite searches for the credit
counterpairs. Both select the primary focus, and success receives its return. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (success candidate : Bool) (ω : Ω)
local notation "E" => experiment B hB success candidate
local notation "G" => StateExperiment.supportHistory (experiment B hB success candidate) ω

theorem initial_guard (c : Bool) (i : Fin 4) :
    (G).reads.guards c ((G).realPath 0) i =
      if c then mindActivity (start success candidate).val i-3/100
      else if i.val<3 then mindActivity (start success candidate).val i-2/5 else -1 := by
  have hreads : (G).reads=InspectionTiming.mind.reads := rfl
  have hstart : ((G).realPath 0) = start success candidate :=
    Subtype.ext (physicalGlobal_state_zero G)
  rw [hreads,hstart]
  cases c
  · rw [InspectionTiming.guard_action]
    simp only [Bool.false_eq_true,ite_false]
    rw [(InspectionTiming.reads (physicalReadState i (start success candidate))).2]
    change (if i.val<3 then (mindActivity (start success candidate).val i+0-0)-2/5 else -1)=_
    simp
  · exact InspectionTiming.guard_focus _ _

theorem initial_score (c : Bool) (i : Fin 4) :
    (G).reads.scores c ((G).realPath 0) i = mindActivity (start success candidate).val i := by
  have hstart : ((G).realPath 0)=start success candidate :=
    Subtype.ext (physicalGlobal_state_zero G)
  have hreads : (G).reads=InspectionTiming.mind.reads := rfl
  rw [hreads,hstart]
  cases c
  · change InspectionTiming.mind.reads.output (physicalReadState i (start success candidate))=_
    rw [(InspectionTiming.reads (physicalReadState i (start success candidate))).2]
    change mindActivity (start success candidate).val i+0-0=_
    simp
  · exact (InspectionTiming.reads (physicalReadState i (start success candidate))).1

theorem native_focus : (((G).native (1/100) true).search 0).event=some (0,3) := by
  let S := (G).native (1/100) true
  have h := (native_release_iff (S.search 0) (by rw [S.initial_release]; norm_num) 3).mpr
    ⟨?_,?_,?_⟩
  · simpa only [S.initial_release] using h
  · rw [S.initial_release,initial_guard]
    norm_num
  · intro j _
    rw [S.initial_release,initial_score,initial_score]
    fin_cases j <;> cases success <;> norm_num
  · intro j _ he
    rw [S.initial_release,initial_score,initial_score] at he
    fin_cases j <;> cases success <;> norm_num at *

theorem native_success :
    ((((experiment B hB true candidate).supportHistory ω).native (1/100) false).search 0).event=
      some (0,0) := by
  let D := (experiment B hB true candidate).supportHistory ω
  let S := D.native (1/100) false
  have h := (native_release_iff (S.search 0) (by rw [S.initial_release]; norm_num) 0).mpr
    ⟨?_,?_,?_⟩
  · simpa only [S.initial_release] using h
  · rw [S.initial_release,initial_guard]
    norm_num
  · intro j hj
    rw [S.initial_release,initial_guard] at hj
    rw [S.initial_release,initial_score,initial_score]
    fin_cases j <;> norm_num at *
  · intro j _ _
    exact Fin.zero_le j

/-- A direct short-horizon upper bound, before and after returns. It uses
the normalized target's universal cap and pays for reflected activity noise. -/
theorem activity_short (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|< allowance)
    {t : ℝ} (ht : t∈Icc 0 (1/100)) (i : Fin 4)
    (hx : mindActivity (start success candidate).val i≤1/10) :
    mindActivity ((G).state t) i≤1/10+(9/10)*t+2*allowance := by
  have hn := (G).activity_near_targetConv i (t1 := 1/100) (ϖ := allowance)
    (fun s hs ↦ (hnoise s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast hs.2)) _).le) t ht
  have hstart : (G).state 0=(start success candidate).val := physicalGlobal_state_zero G
  have hν : (G).data.activity.ν=1 := by
    change mind.drift.activity.ν=1
    norm_num [mind,data,InspectionTiming.data,RationalMind.toInstance,EquationInstance.drift]
  have hg : (G).data.activity.g=1/10 := by
    change mind.drift.activity.g=1/10
    norm_num [mind,data,InspectionTiming.data,RationalMind.toInstance,EquationInstance.drift]
  have hm := expConv_mono (ν := 1) (by norm_num) ht.1 hx
    ((G).target_integrable i ht.1) (intervalIntegrable_const (c := (9/10:ℝ)))
    (fun s _ ↦ by have h := ((G).target_bounds i s).2; rw [hg] at h; linarith)
  have heq : expConv 1 (1/10) (fun _ ↦ (9/10:ℝ)) t =
      (1/10)*Real.exp (-t)+(9/10)*(1-Real.exp (-t)) := by
    rw [expConv_eq]
    simp only [one_mul,neg_mul]
    rw [intervalIntegral.integral_mul_const]
    have hk := expKernel_integral (ν := 1) (by norm_num) t
    simp only [one_mul,neg_mul] at hk
    rw [hk]
    ring
  rw [heq] at hm
  have he := Real.add_one_le_exp (-t)
  have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hconv : (G).targetConv i t = expConv 1 (mindActivity (start success candidate).val i)
      ((G).target i) t := by rw [PhysicalGlobalData.targetConv,hstart,hν]
  rw [hconv] at hn
  linarith [(abs_le.mp hn).2]

theorem native_failure
    (hω : (experiment B hB false candidate).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c,
      |((experiment B hB false candidate).supportHistory ω).driver t c|< allowance) :
    ((((experiment B hB false candidate).supportHistory ω).native (1/100) false).search
      0).event=none := by
  let D := (experiment B hB false candidate).supportHistory ω
  apply (native_none_iff ((D.native (1/100) false).search 0)).mpr
  intro t ht i
  rw [(D.native (1/100) false).initial_release] at ht
  have hreads : D.reads=InspectionTiming.mind.reads := rfl
  rw [hreads,InspectionTiming.guard_action]
  split_ifs with hi
  · have hx0 : mindActivity (start false candidate).val i≤1/10 := by
      fin_cases i <;> norm_num at *
    have hx := activity_short B hB false candidate ω hnoise ht i hx0
    have hv := (run_box B hB false candidate ω hω hnoise t ht).2.1
    have h0 := hv i 0 ()
    have h1 := hv i 1 ()
    rw [(InspectionTiming.reads (physicalReadState i (D.realPath t))).2]
    change mindActivity (D.state t) i+mindValue (D.state t) i 0 ()-
      mindValue (D.state t) i 1 ()-2/5<0
    norm_num [valueBudget,allowance] at h0 h1 hx
    linarith [(abs_le.mp h0).2,(abs_le.mp h1).1,ht.2]
  · norm_num

theorem success_return
    (hω : (experiment B hB true candidate).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t∈Ioc 0 (1/100)) :
    ((experiment B hB true candidate).supportHistory ω).input t=returnVector (.inl 0) := by
  let Exp := experiment B hB true candidate
  let D := Exp.supportHistory ω
  rw [input_from_record B hB true candidate ω hω (1/100) t
    (by norm_num; exact ⟨ht.1.le,ht.2⟩)]
  have hh := Exp.support_record_eq (1/100) false 0 ω
  have he := native_success B hB candidate ω
  have hH : ((1/100:ℝ≥0):ℝ)=(1/100:ℝ) := by norm_num
  rw [hH,he] at hh
  change ((D.toFinite (1/100)).coupledHistory false).val.val 0=(0,Sum.inl 0) at hh
  dsimp only [D,Exp] at hh
  simp [received,actionPast,hh,ht.1]

end
end MindFormal.InspectionTiming.Credit
