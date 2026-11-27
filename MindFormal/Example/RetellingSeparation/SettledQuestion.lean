import MindFormal.Example.RetellingSeparation.QuestionEndpoint
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem question_settled_floor
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i : Contents) {lo : ℝ} (hlo : lo ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t ∈ Ico delay 100, lo ≤ (ℛ).target i t)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) :
    lo-lo/1024-4*innovationAllowance ≤ (ℛ).x t i := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hDt : delay < t := by linarith [ht.1,epsilon_pos]
  have hf := activity_floor_endpoint (ℛ) i hD0 hDt hlo.1 hlo.2 allowance_pos.le (by
    intro u hu
    exact hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hu.2.trans (ht.2.trans (by norm_num [horizon])))) _) (by
        intro u hu
        exact hT u ⟨hu.1,hu.2.trans_le ht.2⟩)
  change lo-lo*Real.exp (-(ℛ).data.activity.ν*(t-delay))-4*innovationAllowance ≤ (ℛ).x t i at hf
  have he := exp_neg_ten (a:=(ℛ).data.activity.ν*(t-delay)) (by
    change 10 ≤ ((10^20 : ℚ) : ℝ)*(t-delay)
    have htime := ht.1
    norm_num [epsilon] at htime ⊢
    linarith)
  norm_num at he
  rw [← neg_mul] at he
  have hm := mul_le_mul_of_nonneg_left he hlo.1
  linarith

end
end MindFormal.RetellingSeparation
