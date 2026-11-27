import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionClosure
import MindFormal.Example.RetellingSeparation.Symmetric.CuePool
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

theorem cue_off_J
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i) (hic : i ≠ cue) :
    J t i=0 :=
  max_eq_right (question_closed_off_raw s hs G hG use false high ω hω hb t ht i hi hic).le

theorem cue_event_J_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    21+(209/10)*(ℛ).x t cue ≤ J t event ∧
      J t event ≤ 211/10+(321/10)*(ℛ).x t cue := by
  have hsmall := (question_closed_activity_bounds s hs G hG use false high ω hω hb t ht).2
  have hr := abs_lt.mp (question_event_raw s hs G hG use false high ω hω hb t ht hsmall)
  change -errorBudget < questionRaw s hs G hG use false high ω t event-
      (421/20+(ℛ).W t event cue*(ℛ).x t cue) ∧
    questionRaw s hs G hG use false high ω t event-
      (421/20+(ℛ).W t event cue*(ℛ).x t cue) < errorBudget at hr
  have hw := question_event_cue_weight s hs G hG use false high ω hω hb t ht
  have hx : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hl := mul_le_mul_of_nonneg_right hw.1.le hx
  have hu := mul_le_mul_of_nonneg_right hw.2.le hx
  have hE : errorBudget < (1/1000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hrlo : 21+(209/10)*(ℛ).x t cue ≤ questionRaw s hs G hG use false high ω t event := by
    nlinarith
  have hrhi : questionRaw s hs G hG use false high ω t event ≤
      211/10+(321/10)*(ℛ).x t cue := by
    nlinarith
  exact ⟨hrlo.trans (le_max_left _ _),max_le hrhi (by positivity)⟩

theorem cue_detail_J_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement)
    {A : ℝ} (hA : 0 ≤ A) (hw : (ℛ).W t i cue ≤ A) :
    J t i ≤ A*(ℛ).x t cue+errorBudget := by
  have hsmall := (question_closed_activity_bounds s hs G hG use false high ω hω hb t ht).2
  have hr := abs_lt.mp (question_detail_raw s hs G hG use false high ω hb t ht i hi hsmall)
  change -(errorBudget/100) < questionRaw s hs G hG use false high ω t i-
      (-1+(ℛ).W t i cue*(ℛ).x t cue) ∧
    questionRaw s hs G hG use false high ω t i-
      (-1+(ℛ).W t i cue*(ℛ).x t cue) < errorBudget/100 at hr
  have hx : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hp := mul_le_mul_of_nonneg_right hw hx
  have hE : 0 < errorBudget := by norm_num [errorBudget,epsilon]
  apply max_le
  · change questionRaw s hs G hG use false high ω t i ≤ _
    linarith
  · exact add_nonneg (mul_nonneg hA hx) hE.le

end
end MindFormal.RetellingSeparation.Symmetric
