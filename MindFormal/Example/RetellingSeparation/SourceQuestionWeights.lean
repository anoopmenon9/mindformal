import MindFormal.Example.RetellingSeparation.QuestionRelations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem inactive_relation_upper
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i k : Contents) (hk : preparedPresence k = 0) :
    (ℛ).W t i k ≤ initialRelation i k+2*innovationAllowance := by
  have hw := abs_le.mp (inactive_retention s hs G hG use sourceQuery high ω hb t ht i k hk)
  have hclock := receiverClock_nonnegative s hs G hG use sourceQuery high ω i ht.1
  have he : Real.exp (-receiverClock s hs G hG use sourceQuery high ω i t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right he (initialRelation_nonnegative i k)
  linarith

theorem source_question_event_weight
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) : |(ℛ).W t event source| ≤ 2*innovationAllowance := by
  have hw := inactive_retention s hs G hG use sourceQuery high ω hb t ht event source
    (by norm_num [preparedPresence,source,cue,original,replacement])
  have h0 : initialRelation event source=0 := by
    norm_num [initialRelation,event,original,replacement,highOne,highTwo,lowOne,lowTwo]
  simpa only [h0,mul_zero,sub_zero] using hw

theorem source_question_used_weight
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    (ℛ).W t i source < 11/1000 := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hDH : delay ≤ horizon := by norm_num [delay,questionLength,epsilon,horizon]
  have hw := abs_le.mp (inactive_retention s hs G hG use sourceQuery high ω hb delay
    ⟨hD0,hDH⟩ i source (by norm_num [preparedPresence,source,cue,original,replacement]))
  have hA := (delay_used_clock s hs G hG use sourceQuery high ω hω hb i hi).1
  have he := Real.exp_le_exp.mpr (neg_le_neg hA.le)
  have hi8 : initialRelation i source ≤ 8 := by unfold initialRelation; split_ifs <;> norm_num
  have hm := mul_le_mul hi8 he (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 8)
  have hd : (ℛ).W delay i source < 1/100 := by linarith [exp_small_source]
  have hchange := abs_le.mp (question_relation_change s hs G hG use sourceQuery high ω hb t ht i
    source)
  have hn : queryWriteBill < (1/1000 : ℝ) := by norm_num
    [queryWriteBill,innovationAllowance,epsilon]
  linarith

theorem source_question_unused_weight
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    |(ℛ).W t i source-initialRelation i source| < errorBudget/1000 := by
  have hw := delay_unused_inactive_change s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩ i source hi
    (by norm_num [preparedPresence,source,cue,original,replacement]) hu
  have hd := question_relation_change s hs G hG use sourceQuery high ω hb t ht i source
  have hh := (abs_add_le ((ℛ).W t i source-(ℛ).W delay i source)
    ((ℛ).W delay i source-initialRelation i source)).trans (add_le_add hd hw)
  rw [sub_add_sub_cancel] at hh
  have hn : queryWriteBill+(2*epsilon+7000*innovationAllowance) < errorBudget/1000 := by
    norm_num [queryWriteBill,innovationAllowance,errorBudget,epsilon]
  exact hh.trans_lt hn

end
end MindFormal.RetellingSeparation
