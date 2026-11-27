import MindFormal.Example.RetellingSeparation.CueActivities
import MindFormal.Example.RetellingSeparation.NoneCueTargets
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

theorem none_cue_target_lead
    (hω : (experiment s hs G hG Use.none false high preparation).own.data.toPhysicalNoiseData.Good
      ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.none false high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    let A := questionJ s hs G hG Use.none false high ω t
    83/10000 ≤ normalizedTarget 1 (1/1000) A original ∧
      7/1000 ≤ normalizedTarget 1 (1/1000) A original-normalizedTarget 1 (1/1000) A replacement :=
        by
  dsimp only
  let R := (experiment s hs G hG Use.none false high preparation).supportHistory ω
  let A := questionJ s hs G hG Use.none false high ω t
  have hD : t ∈ Icc delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hz := none_cue_query_settled s hs G hG high ω hω hb t ht
  have hz0 : 0 ≤ R.x t cue := (R.realPath t).property.1 cue
  have hdW := abs_lt.mp (question_unused_cue_weight s hs G hG Use.none false high ω hω hb
    t hD original (Or.inl rfl) (by intro _ _; rfl))
  have hbW := abs_lt.mp (question_unused_cue_weight s hs G hG Use.none false high ω hω hb
    t hD replacement (Or.inr rfl) (by intro _ _; rfl))
  have hd0 : initialRelation original cue=8 := by norm_num [initialRelation,original,cue]
  have hb0 : initialRelation replacement cue=6 := by norm_num
    [initialRelation,original,replacement,cue]
  rw [hd0] at hdW
  rw [hb0] at hbW
  have hE : errorBudget/1000<(1/10000 : ℝ) ∧ errorBudget<(1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hri := abs_lt.mp (cue_detail_raw_error s hs G hG Use.none high ω hω hb t hD original
    (Or.inl rfl))
  have hrj := abs_lt.mp (cue_detail_raw_error s hs G hG Use.none high ω hω hb t hD replacement
    (Or.inr rfl))
  have hwi : 799/100 ≤ R.W t original cue := by linarith [hdW.1]
  have hwj : R.W t replacement cue ≤ 601/100 := by linarith [hbW.2]
  have hpi := mul_le_mul_of_nonneg_right hwi hz0
  have hpj := mul_le_mul_of_nonneg_right hwj hz0
  have hwin : 219/500 ≤ questionRaw s hs G hG Use.none false high ω t original := by nlinarith
  have hdiff : 7/20 ≤ questionRaw s hs G hG Use.none false high ω t original-
      questionRaw s hs G hG Use.none false high ω t replacement := by nlinarith
  have hJw : 219/500 ≤ A original := hwin.trans (le_max_left _ _)
  have hJd : 7/20 ≤ A original-A replacement := clipped_lead (by linarith) hdiff
  have hpool := (none_cue_question_targets s hs G hG high ω hω hb t hD).1.le
  exact ⟨normalized_target_lower A original (c:=83/10000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith),
    normalized_target_lead A original replacement (c:=7/1000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith) (by linarith)⟩

end
end MindFormal.RetellingSeparation
