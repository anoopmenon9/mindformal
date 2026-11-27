import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ZeroRow
import MindFormal.Example.RetellingSeparation.Symmetric.DelayBackgroundRelations
import MindFormal.Example.RetellingSeparation.Symmetric.DelayEvent
import MindFormal.Example.RetellingSeparation.Symmetric.DelayUnused
import MindFormal.Example.RetellingSeparation.Symmetric.DelaySource
import MindFormal.Example.RetellingSeparation.Symmetric.DriftBounds
import MindFormal.Tools.RetellingSeparation.Settling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option exponentiation.threshold 1024

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def queryWriteBill : ℝ := 10^8*epsilon+2*innovationAllowance

theorem queryWriteBill_small : queryWriteBill < errorBudget/1000 := by
  norm_num [queryWriteBill,errorBudget,epsilon,innovationAllowance]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem question_relation_change
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i k : Contents) :
    |(ℛ).W t i k-(ℛ).W delay i k| ≤ queryWriteBill := by
  apply short_phase_relation_bill s hs G hG use sourceQuery high ω hb
    (by norm_num [delay,questionLength,epsilon]) ht.1
    (ht.2.trans (by norm_num [horizon]))
  unfold delay
  linarith [ht.2]

theorem question_background_cue_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : background i) :
    (ℛ).W t i cue < 21/10000 := by
  have he := delay_background_cue_upper s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩ i hi
  have hw := abs_le.mp (question_relation_change s hs G hG use sourceQuery high ω hb t ht i cue)
  have hn : queryWriteBill < (1/10000 : ℝ) := by
    norm_num [queryWriteBill,epsilon,innovationAllowance]
  linarith

theorem question_zero_row_cue
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = cue ∨ i = source) :
    |(ℛ).W t i cue| < errorBudget/1000 := by
  have he := delay_question_cue_small s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩ i hi
  have hw := question_relation_change s hs G hG use sourceQuery high ω hb t ht i cue
  have hh := (abs_add_le ((ℛ).W t i cue-(ℛ).W delay i cue) ((ℛ).W delay i cue)).trans
    (add_le_add hw he)
  simp only [sub_add_cancel] at hh
  have hn : queryWriteBill+errorBudget/10000 < errorBudget/1000 := by
    norm_num [queryWriteBill,errorBudget,epsilon,innovationAllowance]
  exact hh.trans_lt hn

theorem delay_background_entry
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i : Contents) (hi : background i) : (ℛ).x delay i ≤ 9*innovationAllowance := by
  have hh := delay_background_bound s hs G hG use sourceQuery high ω hω hb delay
    ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩ i hi
  have he := exp_neg_three_hundred (a:=(ℛ).data.activity.ν*delay)
    (by change 300 ≤ ((10^20 : ℚ) : ℝ)*delay; norm_num [delay,questionLength,epsilon])
  have hi0 : 0 ≤ initialActivity i := by
    unfold initialActivity
    split_ifs <;> norm_num
  have hp := mul_le_mul (initialActivity_le i) he (Real.exp_pos _).le (by norm_num : (0 : ℝ)≤3/4)
  have hnum : (3/4 : ℝ)*(1/2)^300 ≤ innovationAllowance := by
    norm_num [innovationAllowance,epsilon]
  rw [neg_mul] at hh
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
