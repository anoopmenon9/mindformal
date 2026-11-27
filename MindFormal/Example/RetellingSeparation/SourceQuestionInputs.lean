import MindFormal.Example.RetellingSeparation.SourceQuestionWeights
import MindFormal.Example.RetellingSeparation.QuestionClosure
import MindFormal.Example.RetellingSeparation.SourcePool
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use true high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => questionJ s hs G hG use true high ω

theorem source_off_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i) (hiq : i ≠ source) :
    J t i=0 :=
  max_eq_right (question_closed_off_raw s hs G hG use true high ω hω hb t ht i hi hiq).le

theorem source_event_J_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) : 21 ≤ J t event ∧ J t event ≤ 211/10 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hx := question_closed_activity_bounds s hs G hG use true high ω hω hb t ht
  have hz : (ℛ).x t source ∈ Icc (0 : ℝ) (8/25) := ⟨((ℛ).realPath t).property.1 source,hx.1⟩
  have hr := abs_lt.mp (question_event_raw s hs G hG use true high ω hω hb t ht hx.2)
  change -errorBudget < questionRaw s hs G hG use true high ω t event-
      (421/20+(ℛ).W t event source*(ℛ).x t source) ∧
    questionRaw s hs G hG use true high ω t event-
      (421/20+(ℛ).W t event source*(ℛ).x t source) < errorBudget at hr
  have hw := abs_le.mp (source_question_event_weight s hs G hG use true high ω hb t htH)
  have hlo := mul_le_mul_of_nonneg_right hw.1 hz.1
  have hhi := mul_le_mul_of_nonneg_right hw.2 hz.1
  have hn : errorBudget+innovationAllowance < (1/1000 : ℝ) := by
    norm_num [errorBudget,innovationAllowance,epsilon]
  refine ⟨question_event_J_lower s hs G hG use true high ω hω hb t ht hx.2,?_⟩
  apply max_le _ (by norm_num)
  change questionRaw s hs G hG use true high ω t event ≤ 211/10
  nlinarith [hz.2,allowance_pos]

theorem source_detail_J_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement)
    {A : ℝ} (hA : 0 ≤ A) (hw : (ℛ).W t i source ≤ A) :
    J t i ≤ A*(ℛ).x t source+errorBudget := by
  have hx := question_closed_activity_bounds s hs G hG use true high ω hω hb t ht
  have hr := abs_lt.mp (question_detail_raw s hs G hG use true high ω hb t ht i hi hx.2)
  change -(errorBudget/100) < questionRaw s hs G hG use true high ω t i-
      (-1+(ℛ).W t i source*(ℛ).x t source) ∧
    questionRaw s hs G hG use true high ω t i-
      (-1+(ℛ).W t i source*(ℛ).x t source) < errorBudget/100 at hr
  have hz : 0 ≤ (ℛ).x t source := ((ℛ).realPath t).property.1 source
  have hp := mul_le_mul_of_nonneg_right hw hz
  have hE : 0 < errorBudget := by norm_num [errorBudget,epsilon]
  exact max_le (by change questionRaw s hs G hG use true high ω t i ≤ _; linarith)
    (add_nonneg (mul_nonneg hA hz) hE.le)

theorem source_question_targets
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    pool 1 (J t) < 37 ∧ 6/25 ≤ normalizedTarget 1 (1/1000) (J t) source ∧
      14/25 ≤ normalizedTarget 1 (1/1000) (J t) event ∧
      ∀ i, i=original ∨ i=replacement → normalizedTarget 1 (1/1000) (J t) i ≤ 1/10 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hz : (ℛ).x t source ∈ Icc (0 : ℝ) (8/25) :=
    ⟨((ℛ).realPath t).property.1 source,
      (question_closed_activity_bounds s hs G hG use true high ω hω hb t ht).1⟩
  have hdW := inactive_relation_upper s hs G hG use true high ω hb t htH original source
    (by norm_num [preparedPresence,source,cue,original,replacement])
  have hbW := inactive_relation_upper s hs G hG use true high ω hb t htH replacement source
    (by norm_num [preparedPresence,source,cue,original,replacement])
  have hd0 : initialRelation original source=8 := by norm_num [initialRelation,original,source,cue]
  have hb0 : initialRelation replacement source=6 := by norm_num
    [initialRelation,original,replacement,source,cue]
  rw [hd0] at hdW
  rw [hb0] at hbW
  have hn : 2*innovationAllowance < (1/10 : ℝ) := by norm_num [innovationAllowance,epsilon]
  exact source_pool_estimates (J t) hz (fun _ ↦ le_max_right _ _)
    (source_off_J s hs G hG use high ω hω hb t ht)
    (question_query_bounds s hs G hG use true high ω hω hb t ht)
    (source_event_J_bounds s hs G hG use high ω hω hb t ht)
    (source_detail_J_upper s hs G hG use high ω hω hb t ht original (Or.inl rfl) (by norm_num) (by
      linarith))
    (source_detail_J_upper s hs G hG use high ω hω hb t ht replacement (Or.inr rfl) (by norm_num)
      (by linarith))

end
end MindFormal.RetellingSeparation
