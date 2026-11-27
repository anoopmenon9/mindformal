import MindFormal.Example.RetellingSeparation.QuestionActivity
import MindFormal.Example.RetellingSeparation.TargetLead
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG Use.none false high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => questionJ s hs G hG Use.none false high ω

theorem none_cue_question_targets
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    pool 1 (J t)<47 ∧ 19/100 ≤ normalizedTarget 1 (1/1000) (J t) cue := by
  have hz := (question_closed_activity_bounds s hs G hG Use.none false high ω hω hb t ht).1
  change (ℛ).x t cue ≤ 8/25 at hz
  have hz0 : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hE : errorBudget/1000<(1/100 : ℝ) ∧ errorBudget<(1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hdW := abs_lt.mp (question_unused_cue_weight s hs G hG Use.none false high ω hω hb
    t ht original (Or.inl rfl) (by intro _ _; rfl))
  have hbW := abs_lt.mp (question_unused_cue_weight s hs G hG Use.none false high ω hω hb
    t ht replacement (Or.inr rfl) (by intro _ _; rfl))
  have hd0 : initialRelation original cue=8 := by norm_num [initialRelation,original,cue]
  have hb0 : initialRelation replacement cue=6 := by norm_num
    [initialRelation,original,replacement,cue]
  rw [hd0] at hdW
  rw [hb0] at hbW
  have hd := cue_detail_J_upper s hs G hG Use.none high ω hω hb t ht original
    (Or.inl rfl) (A:=801/100) (by norm_num) (by linarith)
  have hbb := cue_detail_J_upper s hs G hG Use.none high ω hω hb t ht replacement
    (Or.inr rfl) (A:=601/100) (by norm_num) (by linarith)
  have he := cue_event_J_bounds s hs G hG Use.none high ω hω hb t ht
  have hq := question_query_bounds s hs G hG Use.none false high ω hω hb t ht
  change 9-errorBudget ≤ J t cue ∧ J t cue ≤ 10+errorBudget at hq
  have hpool : pool 1 (J t)<47 := by
    have hp : pool 1 (J t)=1+J t event+J t original+J t replacement+J t cue := by
      simp only [pool,sum_four (J t) cue
        (by norm_num [background,cue,event,original,replacement])
        (cue_off_J s hs G hG Use.none high ω hω hb t ht)]
      ring
    rw [hp]
    linarith [hz]
  refine ⟨hpool,normalized_target_lower (J t) cue (c:=19/100)
    (fun i ↦ le_max_right _ _) (by norm_num) hpool.le ?_⟩
  linarith [hq.1]

theorem none_cue_query_settled
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    9/50<(ℛ).x t cue := by
  have ha100 : delay+10*epsilon<(100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hc : Continuous (fun u ↦ (ℛ).x u cue) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hh : Ico (delay+10*epsilon) 100 ⊆ {u | (189/1000 : ℝ) ≤ (ℛ).x u cue} := by
    intro u hv
    have hD : u ∈ Ico delay 100 := ⟨by linarith [epsilon_pos,hv.1],hv.2⟩
    have hx := question_activity_reference s hs G hG Use.none false high ω hb u hD cue
      (lo:=19/100) (hi:=1) (by norm_num) (by norm_num) (by norm_num) (by
        intro v hvr
        have he := question_target_read s hs G hG Use.none high ω false hω hb v
          ⟨hvr.1.le,hvr.2.trans_lt hv.2⟩ cue
        refine ⟨?_,by linarith [((ℛ).target_bounds cue v).2,(ℛ).data.activity.g_pos]⟩
        rw [he]
        exact (none_cue_question_targets s hs G hG high ω hω hb v
          ⟨hvr.1.le,(hvr.2.trans_lt hv.2).le⟩).2)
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
    change (189/1000 : ℝ) ≤ (ℛ).x u cue
    nlinarith [hx.1]
  have hclosed := closure_minimal hh (isClosed_le continuous_const hc)
  rw [closure_Ico ha100.ne] at hclosed
  have hb' : (189/1000 : ℝ) ≤ (ℛ).x t cue := hclosed ht
  linarith

end
end MindFormal.RetellingSeparation
