import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionActivity
import MindFormal.Run.RetellingSeparation.EndpointLead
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

theorem question_release_lead
    (hb : ∀ t ≤ horizon, ∀ k, |(ℛ).driver t k| ≤ innovationAllowance)
    (i j : Contents) {lo c : ℝ} (hlo : lo ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t ∈ Ico (delay + 10 * epsilon) 100,
      lo ≤ (ℛ).target i t ∧ c ≤ (ℛ).target i t - (ℛ).target j t) :
    lo-errorBudget/1000 < (ℛ).x 100 i ∧
      c-errorBudget/1000 < (ℛ).x 100 i-(ℛ).x 100 j := by
  have ha : 0 ≤ delay+10*epsilon := by norm_num [delay,questionLength,epsilon]
  have ha100 : delay+10*epsilon < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hnoise (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 100) (k : Contents) :
      |(ℛ).driver t.toNNReal (.inr (.inl k))| ≤ innovationAllowance :=
    hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (ht.2.trans (by norm_num [horizon]))) _
  have hstart : -1 ≤ mindActivity ((ℛ).state 0) i-mindActivity ((ℛ).state 0) j := by
    rw [experiment_initial]
    change -1 ≤ initialActivity i-initialActivity j
    have hi0 : 0 ≤ initialActivity i := preparedState_physical.1 i
    linarith [initialActivity_le j]
  have hg := activity_lead_endpoint (ℛ) i j ha ha100 hstart hnoise
    (fun t ht ↦ (hT t ht).2)
  have hf := activity_floor_endpoint (ℛ) i ha ha100 hlo.1 hlo.2 allowance_pos.le
    (fun t ht ↦ hnoise t ht i) (fun t ht ↦ (hT t ht).1)
  change c-(1+c)*Real.exp (-((10^20 : ℚ) : ℝ)*(100-(delay+10*epsilon)))-4*innovationAllowance ≤
    (ℛ).x 100 i-(ℛ).x 100 j at hg
  change lo-lo*Real.exp (-((10^20 : ℚ) : ℝ)*(100-(delay+10*epsilon)))-4*innovationAllowance ≤
    (ℛ).x 100 i at hf
  norm_num only [delay,questionLength,epsilon] at hg hf
  norm_num at hg hf
  have he := exp_neg_ninety (a:=90) le_rfl
  have hsmall : 2*(1/2 : ℝ)^90+4*innovationAllowance < errorBudget/1000 := by
    norm_num [innovationAllowance,errorBudget,epsilon]
  constructor <;> nlinarith [Real.exp_pos (-90),hlo.1,hlo.2,hc.1,hc.2]

end
end MindFormal.RetellingSeparation.Symmetric
