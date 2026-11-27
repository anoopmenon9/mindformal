import MindFormal.Example.RetellingSeparation.CueLeads
import MindFormal.Example.RetellingSeparation.QuestionEndpoint
import MindFormal.Example.RetellingSeparation.NativeReads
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

theorem cue_used_release_activities
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i j : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement))
    (hj : j = original ∨ j = replacement)
    (hj0 : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u j = 0) :
    1/25 < (ℛ).x 100 i ∧ 3/100 < (ℛ).x 100 i-(ℛ).x 100 j := by
  have hp := question_release_lead s hs G hG use false high ω hb i j
    (lo:=43/1000) (c:=1/25) (by constructor <;> norm_num) (by constructor <;> norm_num) (by
      intro t ht
      have hh := cue_used_target_lead s hs G hG use high ω hω hb t ⟨ht.1,ht.2.le⟩ i j hi hj hj0
      have htD : t ∈ Ico delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
      rw [question_target_read s hs G hG use high ω false hω hb t htD i,
        question_target_read s hs G hG use high ω false hω hb t htD j]
      exact hh)
  have hn : errorBudget/1000 < (1/1000 : ℝ) := by norm_num [errorBudget,epsilon]
  exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

theorem cue_none_release_activities
    (hω : (experiment s hs G hG Use.none false high preparation).own.data.toPhysicalNoiseData.Good
      ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.none false high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    let R := (experiment s hs G hG Use.none false high preparation).supportHistory ω
    1/125 < R.x 100 original ∧ 3/500 < R.x 100 original-R.x 100 replacement := by
  dsimp only
  have hp := question_release_lead s hs G hG Use.none false high ω hb original replacement
    (lo:=83/10000) (c:=7/1000) (by constructor <;> norm_num) (by constructor <;> norm_num) (by
      intro t ht
      have hh := none_cue_target_lead s hs G hG high ω hω hb t ⟨ht.1,ht.2.le⟩
      have htD : t ∈ Ico delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
      rw [question_target_read s hs G hG Use.none high ω false hω hb t htD original,
        question_target_read s hs G hG Use.none high ω false hω hb t htD replacement]
      exact hh)
  have hn : errorBudget/1000 < (1/10000 : ℝ) := by norm_num [errorBudget,epsilon]
  exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

theorem cue_question_other_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i ≠ event) :
    (ℛ).x t i ≤ 8/25+8*innovationAllowance := by
  by_cases hd : i=original ∨ i=replacement
  · have hh := (cue_question_activity_bounds s hs G hG use high ω hω hb hu t ht).2 i hd
    linarith [allowance_pos]
  · have hbg : background i := ⟨hi,not_or.mp hd⟩
    have hh := question_closed_activity_bounds s hs G hG use false high ω hω hb t ht
    by_cases hic : i=cue
    · subst i
      have hxq : (ℛ).x t cue ≤ 8/25 := hh.1
      linarith [allowance_pos]
    · have hx := hh.2 i hbg hic
      have hn : 8*innovationAllowance < (8/25 : ℝ) := by norm_num [innovationAllowance,epsilon]
      linarith

theorem cue_release_focus_margin
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) :
    0 ≤ (ℛ).reads.guards true ((ℛ).realPath 100) event ∧
      ∀ i, i ≠ event → (ℛ).reads.scores true ((ℛ).realPath 100) i <
        (ℛ).reads.scores true ((ℛ).realPath 100) event := by
  have ht : (100 : ℝ) ∈ Icc delay 100 :=
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩
  have hh := focused_event_margin s hs G hG use false high ω hω hb 100
    ⟨by norm_num,by norm_num [horizon]⟩ (by
      have he := (cue_question_activity_bounds s hs G hG use high ω hω hb hu 100 ht).1
      linarith) (fun i hi ↦ cue_question_other_activity s hs G hG use high ω hω hb hu 100 ht i hi)
  exact ⟨by linarith [hh.1],fun i hi ↦ by linarith [hh.2 i hi]⟩

end
end MindFormal.RetellingSeparation
