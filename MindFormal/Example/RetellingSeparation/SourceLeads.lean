import MindFormal.Example.RetellingSeparation.SourceActivities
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

theorem source_detail_raw_error
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement) :
    |questionRaw s hs G hG use true high ω t i-
      (-1+(ℛ).W t i source*(ℛ).x t source)| < errorBudget/100 :=
  question_detail_raw s hs G hG use true high ω hb t ht i hi
    (question_closed_activity_bounds s hs G hG use true high ω hω hb t ht).2

theorem practiced_source_original_zero
    (hω : (experiment s hs G hG Use.original true high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.original true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    questionJ s hs G hG Use.original true high ω t original=0 := by
  let R := (experiment s hs G hG Use.original true high preparation).supportHistory ω
  have hz : R.x t source ∈ Icc (0 : ℝ) (8/25) :=
    ⟨(R.realPath t).property.1 source,
      (question_closed_activity_bounds s hs G hG Use.original true high ω hω hb t ht).1⟩
  have hw := source_question_used_weight s hs G hG Use.original true high ω hω hb t ht original
    (Or.inl ⟨rfl,rfl⟩)
  have hr := abs_lt.mp (source_detail_raw_error s hs G hG Use.original high ω hω hb t ht original
    (Or.inl rfl))
  have hp := mul_le_mul_of_nonneg_right hw.le hz.1
  have hn : errorBudget/100 < (1/1000000 : ℝ) := by norm_num [errorBudget,epsilon]
  apply max_eq_right
  change questionRaw s hs G hG Use.original true high ω t original ≤ 0
  nlinarith [hz.2]

theorem practiced_source_target_lead
    (hω : (experiment s hs G hG Use.original true high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.original true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    let A := questionJ s hs G hG Use.original true high ω t
    23/2500 ≤ normalizedTarget 1 (1/1000) A replacement ∧
      23/2500 ≤ normalizedTarget 1 (1/1000) A replacement-normalizedTarget 1 (1/1000) A original
        := by
  dsimp only
  let R := (experiment s hs G hG Use.original true high preparation).supportHistory ω
  let A := questionJ s hs G hG Use.original true high ω t
  have hD : t ∈ Icc delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hz := source_query_settled s hs G hG Use.original high ω hω hb t ht
  have hz0 : 0 ≤ R.x t source := (R.realPath t).property.1 source
  have hw := abs_lt.mp (source_question_unused_weight s hs G hG Use.original true high ω hω hb
    t hD replacement (Or.inr rfl) (by intro _ _; norm_num [ordinaryInput,original,replacement]))
  have hw0 : initialRelation replacement source=6 := by
    norm_num [initialRelation,original,replacement,source,cue]
  rw [hw0] at hw
  have hn : errorBudget/1000 < (1/100 : ℝ) ∧ errorBudget < (1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hwl : 599/100 ≤ R.W t replacement source := by linarith [hw.1]
  have hp := mul_le_mul_of_nonneg_right hwl hz0
  have hr := abs_lt.mp (source_detail_raw_error s hs G hG Use.original high ω hω hb t hD
    replacement (Or.inr rfl))
  have hJw : 151/400 ≤ A replacement :=
    (by nlinarith : (151/400 : ℝ) ≤ questionRaw s hs G hG Use.original true high ω t
      replacement).trans
      (le_max_left _ _)
  have hpool := (source_question_targets s hs G hG Use.original high ω hω hb t hD).1.le
  have hfloor := normalized_target_lower A replacement (c:=23/2500) (fun _ ↦ le_max_right _ _)
    (by norm_num) hpool (by linarith)
  have hd0 := practiced_source_original_zero s hs G hG high ω hω hb t hD
  have hdz : normalizedTarget 1 (1/1000) A original=0 := by
    simp only [normalizedTarget,A,hd0,zero_div]
    norm_num
  exact ⟨hfloor,by rw [hdz,sub_zero]; exact hfloor⟩

theorem unpracticed_source_target_lead
    (hω : (experiment s hs G hG Use.none true high preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG Use.none true high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    let A := questionJ s hs G hG Use.none true high ω t
    21/1000 ≤ normalizedTarget 1 (1/1000) A original ∧
      3/250 ≤ normalizedTarget 1 (1/1000) A original-normalizedTarget 1 (1/1000) A replacement := by
  dsimp only
  let R := (experiment s hs G hG Use.none true high preparation).supportHistory ω
  let A := questionJ s hs G hG Use.none true high ω t
  have hD : t ∈ Icc delay 100 := ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hz := source_query_settled s hs G hG Use.none high ω hω hb t ht
  have hz0 : 0 ≤ R.x t source := (R.realPath t).property.1 source
  have hdW := abs_lt.mp (source_question_unused_weight s hs G hG Use.none true high ω hω hb
    t hD original (Or.inl rfl) (by intro _ _; rfl))
  have hbW := abs_lt.mp (source_question_unused_weight s hs G hG Use.none true high ω hω hb
    t hD replacement (Or.inr rfl) (by intro _ _; rfl))
  have hd0 : initialRelation original source=8 := by norm_num [initialRelation,original,source,cue]
  have hb0 : initialRelation replacement source=6 := by norm_num
    [initialRelation,original,replacement,source,cue]
  rw [hd0] at hdW
  rw [hb0] at hbW
  have hn : errorBudget/1000 < (1/100 : ℝ) ∧ errorBudget < (1/1000000 : ℝ) := by
    norm_num [errorBudget,epsilon]
  have hwd : 799/100 ≤ R.W t original source := by linarith [hdW.1]
  have hwb : R.W t replacement source ≤ 601/100 := by linarith [hbW.2]
  have hpd := mul_le_mul_of_nonneg_right hwd hz0
  have hpb := mul_le_mul_of_nonneg_right hwb hz0
  have hrd := abs_lt.mp (source_detail_raw_error s hs G hG Use.none high ω hω hb t hD original
    (Or.inl rfl))
  have hrb := abs_lt.mp (source_detail_raw_error s hs G hG Use.none high ω hω hb t hD replacement
    (Or.inr rfl))
  have hraw : 83/100 ≤ questionRaw s hs G hG Use.none true high ω t original := by nlinarith
  have hdiff : 9/20 ≤ questionRaw s hs G hG Use.none true high ω t original-
      questionRaw s hs G hG Use.none true high ω t replacement := by nlinarith
  have hJw : 83/100 ≤ A original := hraw.trans (le_max_left _ _)
  have hJd : 9/20 ≤ A original-A replacement := clipped_lead (by linarith) hdiff
  have hpool := (source_question_targets s hs G hG Use.none high ω hω hb t hD).1.le
  exact ⟨normalized_target_lower A original (c:=21/1000) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith),
    normalized_target_lead A original replacement (c:=3/250) (fun _ ↦ le_max_right _ _)
      (by norm_num) hpool (by linarith) (by linarith)⟩

end
end MindFormal.RetellingSeparation
