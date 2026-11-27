import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionActivity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use false high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem cue_activities_before
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Ico delay 100) :
    12/25-4*innovationAllowance ≤ (ℛ).x t event ∧
      ∀ i, i=original ∨ i=replacement → (ℛ).x t i ≤ 3/10+4*innovationAllowance := by
  have hn : 8*innovationAllowance<(1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  have hxD := delay_activity_bounds s hs G hG use false high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩
  have htarget (u : ℝ) (hv : u ∈ Ioc delay t) :=
    regular_cue_question_targets s hs G hG use high ω hω hb hu u ⟨hv.1.le,(hv.2.trans_lt ht.2).le⟩
  constructor
  · have hh := question_activity_reference s hs G hG use false high ω hb t ht event
      (lo:=12/25) (hi:=1) (by norm_num) (by norm_num) (by norm_num) (by
        intro u hv
        have he := question_target_read s hs G hG use high ω false hω hb u
          ⟨hv.1.le,hv.2.trans_lt ht.2⟩ event
        refine ⟨?_,by linarith [((ℛ).target_bounds event u).2,(ℛ).data.activity.g_pos]⟩
        rw [he]
        exact (htarget u hv).2.2.1)
    have hp : 0 ≤ ((ℛ).x delay event-12/25)*Real.exp (-(ℛ).data.activity.ν*(t-delay)) :=
      mul_nonneg (by linarith [hxD.1]) (Real.exp_pos _).le
    unfold referenceActivity at hh
    linarith [hh.1]
  · intro i hi
    have hie : i ≠ event := by
      rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
    have hh := question_activity_reference s hs G hG use false high ω hb t ht i
      (lo:=0) (hi:=3/10) (by norm_num) (by norm_num) (by norm_num) (by
        intro u hv
        have he := question_target_read s hs G hG use high ω false hω hb u
          ⟨hv.1.le,hv.2.trans_lt ht.2⟩ i
        exact ⟨((ℛ).target_bounds i u).1,by rw [he]; exact (htarget u hv).2.2.2 i hi⟩)
    have hp : ((ℛ).x delay i-3/10)*Real.exp (-(ℛ).data.activity.ν*(t-delay)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hxD.2 i hie]) (Real.exp_pos _).le
    unfold referenceActivity at hh
    linarith [hh.2]

theorem cue_question_activity_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    12/25-4*innovationAllowance ≤ (ℛ).x t event ∧
      ∀ i, i=original ∨ i=replacement → (ℛ).x t i ≤ 3/10+4*innovationAllowance := by
  have hD : delay ≠ (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hc (i : Contents) : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  constructor
  · have hh := closure_minimal
      (show Ico delay 100 ⊆ {u | 12/25-4*innovationAllowance ≤ (ℛ).x u event} from
        fun u hv ↦ (cue_activities_before s hs G hG use high ω hω hb hu u hv).1)
      (isClosed_le continuous_const (hc event))
    rw [closure_Ico hD] at hh
    exact hh ht
  · intro i hi
    have hh := closure_minimal
      (show Ico delay 100 ⊆ {u | (ℛ).x u i ≤ 3/10+4*innovationAllowance} from
        fun u hv ↦ (cue_activities_before s hs G hG use high ω hω hb hu u hv).2 i hi)
      (isClosed_le (hc i) continuous_const)
    rw [closure_Ico hD] at hh
    exact hh ht

theorem cue_query_settled
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    7/50<(ℛ).x t cue := by
  have ha100 : delay+10*epsilon<(100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hc : Continuous (fun u ↦ (ℛ).x u cue) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh : Ico (delay+10*epsilon) 100 ⊆ {u | (143/1000 : ℝ) ≤ (ℛ).x u cue} := by
    intro u hv
    have hD : u ∈ Ico delay 100 := ⟨by linarith [epsilon_pos,hv.1],hv.2⟩
    have hx := question_activity_reference s hs G hG use false high ω hb u hD cue
      (lo:=18/125) (hi:=1) (by norm_num) (by norm_num) (by norm_num) (by
        intro v hvr
        have he := question_target_read s hs G hG use high ω false hω hb v
          ⟨hvr.1.le,hvr.2.trans_lt hv.2⟩ cue
        refine ⟨?_,by linarith [((ℛ).target_bounds cue v).2,(ℛ).data.activity.g_pos]⟩
        rw [he]
        exact (regular_cue_question_targets s hs G hG use high ω hω hb hu v
          ⟨hvr.1.le,(hvr.2.trans_lt hv.2).le⟩).2.1)
    have he := exp_neg_ten (a:=(ℛ).data.activity.ν*(u-delay)) (by
      change 10 ≤ ((10^20 : ℚ) : ℝ)*(u-delay)
      have htime := hv.1
      norm_num [epsilon] at htime ⊢
      linarith)
    have hx0 : 0 ≤ (ℛ).x delay cue := ((ℛ).realPath delay).property.1 cue
    have hp := mul_nonneg hx0 (Real.exp_pos (-(ℛ).data.activity.ν*(u-delay))).le
    have hn : 4*innovationAllowance<(1/100000 : ℝ) := by norm_num [innovationAllowance,epsilon]
    unfold referenceActivity at hx
    norm_num at he
    rw [← neg_mul] at he
    change (143/1000 : ℝ) ≤ (ℛ).x u cue
    nlinarith [hx.1]
  have hclosed := closure_minimal hh (isClosed_le continuous_const hc)
  rw [closure_Ico ha100.ne] at hclosed
  have hb' : (143/1000 : ℝ) ≤ (ℛ).x t cue := hclosed ht
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
