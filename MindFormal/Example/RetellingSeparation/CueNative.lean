import MindFormal.Example.RetellingSeparation.CueEndpoint
import MindFormal.Example.RetellingSeparation.QuestionNative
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
local notation "ℰ" => experiment s hs G hG use false high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem cue_used_native_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i j : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement))
    (hj : j = original ∨ j = replacement) (hne : i ≠ j)
    (hj0 : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u j = 0) :
    (((ℛ).native horizon false).search 1).event=some (100,i) := by
  have hx := cue_used_release_activities s hs G hG use high ω hω hb i j hi hj hj0
  exact first_question_native_answer s hs G hG use false high ω hω hb i j
    (hi.imp And.right And.right) hj hne (by linarith [hx.1]) (by linarith [hx.2])

theorem cue_original_native_answer
    (hω : (experiment s hs G hG Use.original false high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.original false high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    ((((experiment s hs G hG Use.original false high preparation).supportHistory ω).native horizon
      false).search 1).event=
      some (100,original) := by
  exact cue_used_native_answer s hs G hG Use.original high ω hω hb original replacement
    (Or.inl ⟨rfl,rfl⟩) (Or.inr rfl) (by norm_num [original,replacement])
    (by intro _ _; norm_num [ordinaryInput,original,replacement])

theorem cue_replacement_native_answer
    (hω : (experiment s hs G hG Use.replacement false high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.replacement false high preparation).supportHistory ω).driver t
        c| ≤ innovationAllowance) :
    ((((experiment s hs G hG Use.replacement false high preparation).supportHistory ω).native
      horizon false).search 1).event=
      some (100,replacement) := by
  exact cue_used_native_answer s hs G hG Use.replacement high ω hω hb replacement original
    (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl) (by norm_num [original,replacement])
    (by intro _ _; norm_num [ordinaryInput,original,replacement])

theorem cue_none_native_answer
    (hω : (experiment s hs G hG Use.none false high preparation).own.data.toPhysicalNoiseData.Good
      ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.none false high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    ((((experiment s hs G hG Use.none false high preparation).supportHistory ω).native horizon
      false).search 1).event=
      some (100,original) := by
  have hx := cue_none_release_activities s hs G hG high ω hω hb
  exact first_question_native_answer s hs G hG Use.none false high ω hω hb original replacement
    (Or.inl rfl) (Or.inr rfl) (by norm_num [original,replacement]) hx.1 hx.2

theorem cue_native_focus_at_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) :
    (((ℛ).native horizon true).search 100).event=some (100,event) := by
  have ht : (100 : ℝ) ∈ Icc delay 100 :=
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩
  apply first_question_native_focus s hs G hG use false high ω hω hb
  · have hh := (cue_question_activity_bounds s hs G hG use high ω hω hb hu 100 ht).1
    linarith
  · exact fun i hi ↦ cue_question_other_activity s hs G hG use high ω hω hb hu 100 ht i hi

end
end MindFormal.RetellingSeparation
