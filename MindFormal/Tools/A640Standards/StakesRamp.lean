import MindFormal.Tools.A640Standards.AffineExit
import MindFormal.Tools.RetellingSeparation.LinearRamp
import MindFormal.Tools.FiniteDecisionTests

set_option linter.style.header false

namespace MindFormal.A640Standards.StakesRamp
noncomputable section
open Set FiniteDecision
open scoped NNReal ENNReal

theorem stake_margin (bi bj di dj Ti Tj z : ℝ) :
    (bj-dj*z)*Ti-(bi-di*z)*Tj =
      bj*Ti-bi*Tj+z*(di*Tj-dj*Ti) := by ring

theorem stake_deadline (h bi di Ti z : ℝ) :
    h*Ti-(bi-di*z) = h*Ti-bi+di*z := by ring

theorem outward_root {a slope : ℝ} (ha : 0 < a) (hs : slope < 0) :
    FirstExit.outward (fun z ↦ 0≤a+slope*(z : ℝ)) =
      (↑(NNReal.mk (-a/slope) (div_pos_of_neg_of_neg (neg_neg_of_pos ha) hs).le) : ℝ≥0∞) := by
  apply FirstExit.cutoff
  intro z _
  change 0≤a+slope*(z : ℝ) ↔ (z : ℝ)≤ -a/slope
  rw [le_div_iff_of_neg hs]
  constructor <;> intro h <;> nlinarith

/-- The initial value is calibrated. Only the named activity comparison
holds its target equal to the ramp; learning of that target is separate. -/
theorem ramp_error {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (p u : ℝ) :
    expConv ν p (fun s ↦ p+u*s) t-(p+u*t) =
      -u/ν*(1-Real.exp (-ν*t)) := by
  have he := RetellingSeparation.ramp_convolution hν ht p u
  have hs : expConv ν p (fun s ↦ p+u*s) t =
      Real.exp (-ν*t)*p+expConv ν 0 (fun s ↦ p+u*s) t := by
    simp only [expConv_eq,mul_zero,zero_add]
  rw [hs,he]
  unfold RetellingSeparation.rampResidual
  ring

theorem ramp_boundary {ν ε u : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hsmall : ν * ε < |u|) :
    let t := -Real.log (1-ν*ε/|u|)/ν
    0 < t ∧ |-u/ν*(1-Real.exp (-ν*t))| = ε := by
  have hu : 0 < |u| := lt_trans (mul_pos hν hε) hsmall
  have hr : 0<1-ν*ε/|u| := sub_pos.mpr ((div_lt_one hu).mpr hsmall)
  have hr1 : 1-ν*ε/|u|<1 := by have := div_pos (mul_pos hν hε) hu; linarith
  dsimp only
  have he : -ν*(-Real.log (1-ν*ε/|u|)/ν)=Real.log (1-ν*ε/|u|) := by field_simp
  constructor
  · exact div_pos (neg_pos.mpr (Real.log_neg hr hr1)) hν
  · rw [he,Real.exp_log hr,abs_mul,abs_div,abs_neg,abs_of_pos hν,
      abs_of_nonneg (by have := div_pos (mul_pos hν hε) hu; linarith :
        0≤1-(1-ν*ε/|u|))]
    field_simp
    ring

theorem bias_directions {b : ℝ} (hb : 0 < b) :
    |b-b| < |b| ∧ |b-(-b)| > |b| := by
  rw [sub_self,abs_zero,abs_of_pos hb,sub_neg_eq_add,abs_of_pos (by linarith)]
  constructor <;> linarith

theorem payoff_scaling {C : Type*} [Fintype C] (q U : C → ℝ)
    {c : ℝ} (hc : 0 < c) : BestReply q (fun a ↦ c*U a) ↔ BestReply q U := by
  rw [bestReply_iff,bestReply_iff]
  have he : mean q (fun a ↦ c*U a)=c*mean q U := by
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring
  simp only [he,mul_le_mul_iff_right₀ hc]

end
end MindFormal.A640Standards.StakesRamp
