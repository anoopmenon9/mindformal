import MindFormal.Example.RetellingSeparation.Switched.CueActivities
import MindFormal.Example.RetellingSeparation.CueLeads
import MindFormal.Example.RetellingSeparation.QuestionEndpoint
import MindFormal.Example.RetellingSeparation.QuestionNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation.Switched
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG Use.switched false high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => questionJ s hs G hG Use.switched false high ω

theorem switched_question_weights
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    2699/100 < (ℛ).W t replacement cue ∧ (ℛ).W t original cue ≤ 1331/100 := by
  have he := switched_delay_weights s hs G hG false high ω hω hb
  have hd := abs_le.mp (question_relation_change s hs G hG Use.switched false high ω hb t ht
    original cue)
  have hbb := abs_le.mp (question_relation_change s hs G hG Use.switched false high ω hb t ht
    replacement cue)
  have hn : queryWriteBill < (1/100:ℝ) := by norm_num [queryWriteBill,epsilon,innovationAllowance]
  exact ⟨by linarith [he.2.2.1],by linarith [he.2.1]⟩

theorem switched_target_lead
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    43/1000 ≤ normalizedTarget 1 (1/1000) (J t) replacement ∧
      29/1000 ≤ normalizedTarget 1 (1/1000) (J t) replacement-normalizedTarget 1 (1/1000) (J t)
        original := by
  have hD : t ∈ Icc delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hz := cue_query_settled s hs G hG Use.switched high ω hω hb rfl t ht
  have hz0 : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hw := switched_question_weights s hs G hG high ω hω hb t hD
  have hri := abs_lt.mp (cue_detail_raw_error s hs G hG Use.switched high ω hω hb t hD replacement
    (Or.inr rfl))
  have hrj := abs_lt.mp (cue_detail_raw_error s hs G hG Use.switched high ω hω hb t hD original
    (Or.inl rfl))
  have hpi := mul_le_mul_of_nonneg_right hw.1.le hz0
  have hpj := mul_le_mul_of_nonneg_right hw.2 hz0
  have hE : errorBudget < (1/1000000:ℝ) := by norm_num [errorBudget,epsilon]
  have hwin : 277/100 ≤ questionRaw s hs G hG Use.switched false high ω t replacement := by
    nlinarith
  have hdiff : 9/5 ≤ questionRaw s hs G hG Use.switched false high ω t replacement-
      questionRaw s hs G hG Use.switched false high ω t original := by nlinarith
  have hJw : 277/100 ≤ J t replacement := hwin.trans (le_max_left _ _)
  have hJd : 9/5 ≤ J t replacement-J t original := clipped_lead (by linarith) hdiff
  have hpool := (regular_cue_question_targets s hs G hG Use.switched high ω hω hb rfl t hD).1.le
  exact ⟨normalized_target_lower (J t) replacement (c:=43/1000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith),
    normalized_target_lead (J t) replacement original (c:=29/1000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith) (by linarith)⟩

theorem switched_native_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    (((ℛ).native horizon false).search 1).event=some (100,replacement) := by
  have hp := question_release_lead s hs G hG Use.switched false high ω hb replacement original
    (lo:=43/1000) (c:=29/1000) (by constructor <;> norm_num) (by constructor <;> norm_num) (by
      intro t ht
      have hh := switched_target_lead s hs G hG high ω hω hb t ⟨ht.1,ht.2.le⟩
      have htD : t ∈ Ico delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
      rw [question_target_read s hs G hG Use.switched high ω false hω hb t htD replacement,
        question_target_read s hs G hG Use.switched high ω false hω hb t htD original]
      exact hh)
  have hn : errorBudget/1000 < (1/1000:ℝ) := by norm_num [errorBudget,epsilon]
  exact first_question_native_answer s hs G hG Use.switched false high ω hω hb replacement original
    (Or.inr rfl) (Or.inl rfl) (by norm_num [replacement,original]) (by linarith [hp.1]) (by
      linarith [hp.2])
end
end MindFormal.RetellingSeparation.Switched
