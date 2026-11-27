import MindFormal.Chapters.Ch03.InspectionTiming.CalibrationCorridor
import MindFormal.Chapters.Ch03.InspectionTiming.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Equal declared quality, equal sequential offers, and an actual native
focus still permit opposite finite inspection answers when starts differ. -/
namespace MindFormal.InspectionTiming.Calibration
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem reference_rivals (attention accepted : Bool) {t : ℝ}
    (ht : t∈Icc 0 (1/5)) (i : Fin 4) (hi : i.val<3) (hne : i≠0) :
    reference attention accepted t i+quality i=0 := by
  rw [reference,sequential_early_reference ⟨ht.1,by linarith [ht.2]⟩]
  fin_cases i <;> norm_num [quality] at *

theorem reference_rejects (attention : Bool) {t : ℝ}
    (ht : t∈Icc 0 (1/5)) (i : Fin 4) (hi : i.val<3) :
    reference attention false t i+quality i≤36/100 := by
  rw [reference,sequential_early_reference ⟨ht.1,by linarith [ht.2]⟩]
  have he := Real.add_one_le_exp (-t)
  have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hp := Real.exp_pos (-t)
  cases attention <;> fin_cases i <;> norm_num [initialActivity,quality] at * <;>
    try linarith [ht.2]

theorem reference_accepts (attention : Bool) :
    2/5+1/200<reference attention true (1/5) 0+quality 0 := by
  rw [reference,sequential_early_reference (by norm_num)]
  have he : Real.exp (-(1/5:ℝ))≤5/6 := by
    have h := Real.add_one_le_exp (1/5:ℝ)
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith
  cases attention <;> norm_num [initialActivity,quality] <;> linarith

def cutoff (attention accepted : Bool) : ℝ := 2/5-reference attention accepted (1/5) 0

theorem unequal_cutoffs (attention : Bool) :
    cutoff attention true<quality 0 ∧ quality 0<cutoff attention false := by
  have ha := reference_accepts attention
  have hr := reference_rejects attention (t := 1/5) (by norm_num) 0 (by decide)
  dsimp [cutoff]
  constructor <;> linarith

theorem no_common_classifier :
    ¬∃ a : ℝ, ∀ accepted : Bool, (a≤quality 0 ↔ accepted=true) := by
  rintro ⟨a,ha⟩
  have h := (ha false).mp ((ha true).mpr rfl)
  cases h

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (attention accepted : Bool) (ω : Ω)
local notation "E" => experiment B hB attention accepted
local notation "G" => StateExperiment.supportHistory (experiment B hB attention accepted) ω

theorem initial_guard (c : Bool) (i : Fin 4) :
    (G).reads.guards c ((G).realPath 0) i =
      if c then mindActivity (start attention accepted).val i-3/100
      else if i.val<3 then mindActivity (start attention accepted).val i+quality i-2/5 else -1 := by
  have hreads : (G).reads=mind.reads := rfl
  have hstart : ((G).realPath 0)=start attention accepted :=
    Subtype.ext (physicalGlobal_state_zero G)
  rw [hreads,hstart]
  cases c
  · rw [InspectionTiming.guard_action,(reads (physicalReadState i (start attention accepted))).2]
    change (if i.val<3 then mindActivity (start attention accepted).val i+quality i-0-2/5 else -1)=_
    simp
  · exact InspectionTiming.guard_focus _ _

theorem initial_unqualified (i : Fin 4) : (G).reads.guards false ((G).realPath 0) i<0 := by
  rw [initial_guard]
  cases attention <;> cases accepted <;> fin_cases i <;> norm_num [initialActivity,quality]

theorem native_focus : (((G).native (1/5) true).search 0).event=some (0,0) := by
  let S := (G).native (1/5) true
  have hscore (i : Fin 4) : (G).reads.scores true ((G).realPath 0) i=
      mindActivity (start attention accepted).val i := by
    have hreads : (G).reads=mind.reads := rfl
    have hstart : ((G).realPath 0)=start attention accepted :=
      Subtype.ext (physicalGlobal_state_zero G)
    rw [hreads,hstart]
    exact (reads (physicalReadState i (start attention accepted))).1
  have h := (native_release_iff (S.search 0) (by rw [S.initial_release]; norm_num) 0).mpr
    ⟨?_,?_,fun j _ _ ↦ Fin.zero_le j⟩
  · simpa only [S.initial_release] using h
  · rw [S.initial_release,initial_guard]
    have hb := (initial_bounds attention accepted).1
    norm_num
    linarith
  · intro j _
    rw [S.initial_release,hscore,hscore]
    have hb := (initial_bounds attention accepted).1
    fin_cases j <;> norm_num <;> linarith

theorem no_second_focus (k : ℕ) (hk : 1≤k) :
    (((G).native (1/5) true).search k).event=none := by
  let S := (G).native (1/5) true
  cases he : (S.search k).event with
  | none => rfl
  | some p =>
    have hl := native_event_time_lower S k p.1 p.2 he
    have hh := (S.search k).attained p.1 p.2 he
    have hp : (G).pause true=4 := by
      change mind.pause true=4
      norm_num [mind,data,RationalMind.toInstance]
    rw [hp] at hl
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    linarith [hh.2.1]

theorem native_accepts
    (hω : (experiment B hB attention true).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤1/5 → ∀ c,
      |((experiment B hB attention true).supportHistory ω).driver t c|<allowance) :
    ∃ t∈Ioc (0:ℝ) (1/5),
      ((((experiment B hB attention true).supportHistory ω).native (1/5) false).search
        0).event=some (t,0) := by
  let D := (experiment B hB attention true).supportHistory ω
  let S := D.native (1/5) false
  have hreads : D.reads=mind.reads := rfl
  have herr : EO<1/200 := by norm_num [EO,EX,EV,Q,EW,epsilon,allowance]
  cases he : (S.search 0).event with
  | none =>
    have hfirst : firstActTime D (1/5)=1/5 := by simp [firstActTime,he,S]
    have hs := prefix_score B hB attention true ω hω hnoise
      (t := 1/5) (by rw [hfirst]; norm_num) 0
    have hq := (S.search 0).deferred he (1/5)
      (by rw [S.initial_release]; norm_num) 0
    rw [hreads,InspectionTiming.guard_action] at hq
    norm_num at hq
    rw [hreads] at hs
    have hb := reference_accepts attention
    linarith [(abs_le.mp hs).1]
  | some p =>
    have hat := (S.search 0).attained p.1 p.2 he
    rw [S.initial_release] at hat
    have hp : p.1∈Icc 0 (firstActTime D (1/5)) := by
      rw [firstActTime_of_event D (1/5) he]
      exact ⟨hat.1,le_rfl⟩
    have hs := prefix_score B hB attention true ω hω hnoise hp p.2
    have hq := hat.2.2
    rw [hreads,InspectionTiming.guard_action] at hq
    rw [hreads] at hs
    have hi : p.2=0 := by
      by_contra hn
      split_ifs at hq with hi
      · rw [reference_rivals attention true ⟨hat.1,hat.2.1⟩ p.2 hi hn] at hs
        linarith [(abs_le.mp hs).2]
      · norm_num at hq
    have ht : 0<p.1 := by
      by_contra hn
      have hz : p.1=0 := le_antisymm (not_lt.mp hn) hat.1
      have hg := initial_unqualified B hB attention true ω p.2
      rw [hz] at hat
      exact (not_lt_of_ge hat.2.2) hg
    refine ⟨p.1,⟨ht,hat.2.1⟩,?_⟩
    exact congrArg some (Prod.ext rfl hi)

theorem native_rejects
    (hω : (experiment B hB attention false).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤1/5 → ∀ c,
      |((experiment B hB attention false).supportHistory ω).driver t c|<allowance) :
    ((((experiment B hB attention false).supportHistory ω).native (1/5) false).search
      0).event=none := by
  let D := (experiment B hB attention false).supportHistory ω
  let S := D.native (1/5) false
  cases he : (S.search 0).event with
  | none => rfl
  | some p =>
    have hat := (S.search 0).attained p.1 p.2 he
    rw [S.initial_release] at hat
    have hp : p.1∈Icc 0 (firstActTime D (1/5)) := by
      rw [firstActTime_of_event D (1/5) he]
      exact ⟨hat.1,le_rfl⟩
    have hs := prefix_score B hB attention false ω hω hnoise hp p.2
    have hreads : D.reads=mind.reads := rfl
    have hq := hat.2.2
    rw [hreads,InspectionTiming.guard_action] at hq
    rw [hreads] at hs
    split_ifs at hq with hi
    · have hb := reference_rejects attention ⟨hat.1,hat.2.1⟩ p.2 hi
      have herr : EO<1/100 := by norm_num [EO,EX,EV,Q,EW,epsilon,allowance]
      linarith [(abs_le.mp hs).2]
    · norm_num at hq

theorem counterpair (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (attention : Bool) :
    ∀ accepted : Bool, ∃ good : Set Ω, MeasurableSet good ∧ 0<B.μ.real good ∧
      1-56*Real.exp (-25000)≤B.μ.real good ∧
      ∀ ω∈good,
        (∀ i, ((experiment B hB attention accepted).supportHistory ω).reads.guards false
          (((experiment B hB attention accepted).supportHistory ω).realPath 0) i<0) ∧
        ((((experiment B hB attention accepted).supportHistory ω).native (1/5) true).search
          0).event=
          some (0,0) ∧
        (∀ k : ℕ, 1≤k →
          ((((experiment B hB attention accepted).supportHistory ω).native (1/5) true).search
            k).event=none) ∧
        (if accepted then ∃ t∈Ioc (0:ℝ) (1/5),
          ((((experiment B hB attention accepted).supportHistory ω).native (1/5) false).search
            0).event=
            some (t,0)
        else ((((experiment B hB attention accepted).supportHistory ω).native (1/5) false).search
          0).event=none) := by
  intro accepted
  obtain ⟨good,hgm,hp,hg⟩ := noise_event B hB attention accepted
  refine ⟨good,hgm,noise_positive.trans_le hp,hp,?_⟩
  intro ω hω
  obtain ⟨hok,hn⟩ := hg ω hω
  refine ⟨initial_unqualified B hB attention accepted ω,
    native_focus B hB attention accepted ω,no_second_focus B hB attention accepted ω,?_⟩
  cases accepted
  · exact native_rejects B hB attention ω hok hn
  · exact native_accepts B hB attention ω hok hn

end
end MindFormal.InspectionTiming.Calibration
