import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionRelations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem question_event_cue_weight
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    2099/100 < (ℛ).W t event cue ∧ (ℛ).W t event cue < 3201/100 := by
  have he := delay_event_cue_late s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by linarith [delay_gt]),le_rfl⟩
  have hw := abs_le.mp (question_relation_change s hs G hG use sourceQuery high ω hb t ht event cue)
  have hn : queryWriteBill < (1/100 : ℝ) := by norm_num [queryWriteBill,epsilon,innovationAllowance]
  exact ⟨by linarith,by linarith⟩

theorem question_used_cue_weight
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    2699/100 < (ℛ).W t i cue ∧ (ℛ).W t i cue < 3801/100 := by
  have he := delay_used_cue s hs G hG use sourceQuery high ω hω hb i hi
  have hw := abs_le.mp (question_relation_change s hs G hG use sourceQuery high ω hb t ht i cue)
  have hn : queryWriteBill < (1/100 : ℝ) := by norm_num [queryWriteBill,epsilon,innovationAllowance]
  exact ⟨by linarith,by linarith⟩

theorem question_unused_cue_weight
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents)
    (hi : i = original ∨ i = replacement)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    |(ℛ).W t i cue-initialRelation i cue| < errorBudget/1000 := by
  have he := delay_unused_cue s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩ i hi hu
  have hw := question_relation_change s hs G hG use sourceQuery high ω hb t ht i cue
  have hh := (abs_add_le ((ℛ).W t i cue-(ℛ).W delay i cue)
    ((ℛ).W delay i cue-initialRelation i cue)).trans (add_le_add hw he)
  rw [sub_add_sub_cancel] at hh
  have hn : queryWriteBill+unusedWriteBill < errorBudget/1000 := by
    norm_num [queryWriteBill,unusedWriteBill,errorBudget,epsilon,innovationAllowance]
  exact hh.trans_lt hn

end
end MindFormal.RetellingSeparation.Symmetric
