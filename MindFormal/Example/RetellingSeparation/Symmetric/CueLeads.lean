import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.CueActivities
import MindFormal.Example.RetellingSeparation.TargetLead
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
local notation "J" => questionJ s hs G hG use false high ω

theorem cue_detail_raw_error
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement) :
    |questionRaw s hs G hG use false high ω t i-
      (-1+(ℛ).W t i cue*(ℛ).x t cue)|<errorBudget/100 := by
  exact question_detail_raw s hs G hG use false high ω hb t ht i hi
    (question_closed_activity_bounds s hs G hG use false high ω hω hb t ht).2

theorem cue_used_target_lead
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) (i j : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement))
    (hj : j = original ∨ j = replacement)
    (hj0 : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u j = 0) :
    43/1000 ≤ normalizedTarget 1 (1/1000) (J t) i ∧
      1/25 ≤ normalizedTarget 1 (1/1000) (J t) i-normalizedTarget 1 (1/1000) (J t) j := by
  have hu : use=Use.original ∨ use=Use.replacement ∨ use=Use.none := by
    rcases hi with ⟨hu,_⟩ | ⟨hu,_⟩
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
  have hD : t ∈ Icc delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hz := cue_query_settled s hs G hG use high ω hω hb hu t ht
  have hz0 : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hi' := hi.imp And.right And.right
  have hwi := (question_used_cue_weight s hs G hG use false high ω hω hb t hD i hi).1
  have hwj := abs_lt.mp (question_unused_cue_weight s hs G hG use false high ω hω hb t hD j hj hj0)
  have hj8 : initialRelation j cue ≤ 8 := by
    unfold initialRelation
    split_ifs <;> norm_num
  have hE : errorBudget/1000<(1/100 : ℝ) ∧ errorBudget<(1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hwj' : (ℛ).W t j cue ≤ 801/100 := by linarith [hwj.2]
  have hri := abs_lt.mp (cue_detail_raw_error s hs G hG use high ω hω hb t hD i hi')
  have hrj := abs_lt.mp (cue_detail_raw_error s hs G hG use high ω hω hb t hD j hj)
  have hpi := mul_le_mul_of_nonneg_right hwi.le hz0
  have hpj := mul_le_mul_of_nonneg_right hwj' hz0
  have hwin : 277/100 ≤ questionRaw s hs G hG use false high ω t i := by nlinarith
  have hdiff : 53/20 ≤ questionRaw s hs G hG use false high ω t i-
      questionRaw s hs G hG use false high ω t j := by nlinarith
  have hJw : 277/100 ≤ J t i := hwin.trans (le_max_left _ _)
  have hJd : 53/20 ≤ J t i-J t j := clipped_lead (by linarith) hdiff
  have hpool := (regular_cue_question_targets s hs G hG use high ω hω hb hu t hD).1.le
  exact ⟨normalized_target_lower (J t) i (c:=43/1000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith),
    normalized_target_lead (J t) i j (c:=1/25) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith) (by linarith)⟩

end
end MindFormal.RetellingSeparation.Symmetric
