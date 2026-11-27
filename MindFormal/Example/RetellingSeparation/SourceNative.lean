import MindFormal.Example.RetellingSeparation.SourceLeads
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
  (hG : CompletedEquationGround G) (high : Bool) (ω : Ω)

theorem source_practiced_release_activities
    (hω : (experiment s hs G hG Use.original true high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.original true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    let R := (experiment s hs G hG Use.original true high preparation).supportHistory ω
    9/1000 < R.x 100 replacement ∧ 1/125 < R.x 100 replacement-R.x 100 original := by
  dsimp only
  have hh := question_release_lead s hs G hG Use.original true high ω hb replacement original
    (lo:=23/2500) (c:=23/2500) (by constructor <;> norm_num) (by constructor <;> norm_num) (by
      intro t ht
      have hD : t ∈ Ico delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
      rw [question_target_read s hs G hG Use.original high ω true hω hb t hD replacement,
        question_target_read s hs G hG Use.original high ω true hω hb t hD original]
      exact practiced_source_target_lead s hs G hG high ω hω hb t ⟨ht.1,ht.2.le⟩)
  have hn : errorBudget/1000 < (1/10000 : ℝ) := by norm_num [errorBudget,epsilon]
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem source_practiced_native_answer
    (hω : (experiment s hs G hG Use.original true high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.original true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    ((((experiment s hs G hG Use.original true high preparation).supportHistory ω).native horizon
      false).search 1).event=
      some (100,replacement) := by
  have hx := source_practiced_release_activities s hs G hG high ω hω hb
  exact first_question_native_answer s hs G hG Use.original true high ω hω hb replacement original
    (Or.inr rfl) (Or.inl rfl) (by norm_num [replacement,original])
    (by linarith [hx.1]) (by linarith [hx.2])

theorem source_unpracticed_native_answer
    (hω : (experiment s hs G hG Use.none true high preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.none true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    ((((experiment s hs G hG Use.none true high preparation).supportHistory ω).native horizon
      false).search 1).event=
      some (100,original) := by
  have hh := question_release_lead s hs G hG Use.none true high ω hb original replacement
    (lo:=21/1000) (c:=3/250) (by constructor <;> norm_num) (by constructor <;> norm_num) (by
      intro t ht
      have hD : t ∈ Ico delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
      rw [question_target_read s hs G hG Use.none high ω true hω hb t hD original,
        question_target_read s hs G hG Use.none high ω true hω hb t hD replacement]
      exact unpracticed_source_target_lead s hs G hG high ω hω hb t ⟨ht.1,ht.2.le⟩)
  have hn : errorBudget/1000 < (1/10000 : ℝ) := by norm_num [errorBudget,epsilon]
  exact first_question_native_answer s hs G hG Use.none true high ω hω hb original replacement
    (Or.inl rfl) (Or.inr rfl) (by norm_num [replacement,original])
    (by linarith [hh.1]) (by linarith [hh.2])

theorem source_native_focus_at_answer (use : Use)
    (hω : (experiment s hs G hG use true high preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG use true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    ((((experiment s hs G hG use true high preparation).supportHistory ω).native horizon
      true).search 100).event=
      some (100,event) := by
  have hx := source_question_activity_bounds s hs G hG use high ω hω hb 100
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩
  exact first_question_native_focus s hs G hG use true high ω hω hb (by linarith [hx.1]) hx.2

end
end MindFormal.RetellingSeparation
