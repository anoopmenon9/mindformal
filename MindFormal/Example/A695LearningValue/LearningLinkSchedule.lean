import MindFormal.Example.A695LearningValue.LearningRecallError

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried A595Carried.Omission
open scoped NNReal

/-- The link allowance vanishes on the same growing-blank schedule.
It is bounded by the already proved complete target allowance at coefficient zero. -/
theorem sequenceLinkError_tendsto (a L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (sequenceLinkError a L γ) atTop (𝓝 0) := by
  have hbounds (n : ℕ) : 0 ≤ sequenceLinkError a L γ n ∧
      sequenceLinkError a L γ n ≤ sequenceError a L γ 0 n := by
    have hm : 0 < recallM n := Real.exp_pos _
    have hh := (recallH_pos a.coe_nonneg L.coe_nonneg n).le
    have hr := (recallRadius_pos a.coe_nonneg L.coe_nonneg n).le
    have hq := (recallStep_pos n).le
    have hk : 0 ≤ recallK a L n := by
      unfold recallK
      positivity
    have hb : 0 ≤ γ*recallM n*recallRadius a L n := by positivity
    have hw : 0 ≤ recallM n^3*recallRadius a L n := by positivity
    have he : 0 ≤ probeStateBill (recallParameters n) (recallK a L n)
        (γ*recallM n*recallRadius a L n) (4*recallStep n) := by
      unfold probeStateBill
      positivity
    have hl : 0 ≤ probeLinkBill (recallParameters n) (recallK a L n)
        (γ*recallM n*recallRadius a L n) (recallM n^3*recallRadius a L n)
        (4*recallStep n) L (recallH a L n) := by
      have hp := (recallParameters n).m_pos.le
      unfold probeLinkBill
      positivity
    constructor
    · exact div_nonneg hl hm.le
    · apply (div_le_div_iff_of_pos_right hm).mpr
      unfold probeTargetBill
      simp only [mul_zero,zero_mul,add_zero]
      have hp := (recallParameters n).m_pos.le
      have hx : 0 ≤ (2*recallK a L n+Real.exp (-(2*recallStep n)))*
          (2*Real.exp (-recallStep n)+16*(γ*recallM n*recallRadius a L n)) := by
        positivity
      nlinarith [mul_nonneg hk he,hx,sq_nonneg (recallParameters n).m]
  exact squeeze_zero (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2)
    (recall_error_tendsto a L γ 0)

end
end MindFormal.A695LearningValue.LearningLeading
