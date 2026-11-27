import MindFormal.Tools.A595Carried.OmissionBlocks

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionLeading
noncomputable section
open Set MeasureTheory

theorem net_ten_tail {t : ℝ} (ht : 10 ≤ t) :
    net (1/2) t ≤ net (1/2) 10 ∧ net (9/10) 10 ≤ net (9/10) t := by
  have hneg := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun s : ℝ ↦ -rate (1/2) s) ht
    (fun s hs ↦ (neg_pos.mpr (decrease_rate (t := s) (by linarith [hs.1]))).le)
  have hpos := intervalIntegral.integral_nonneg (μ := volume)
    (f := rate (9/10)) ht (fun _ hs ↦ (increase_rate hs.1).le)
  rw [intervalIntegral.integral_neg,block_integral] at hneg
  rw [block_integral] at hpos
  constructor <;> linarith

theorem zero_block (β γ : ℝ) : blockNet β 0 γ=net β 10 := by
  norm_num [blockNet,net,J01,J11]

end
end MindFormal.A595Carried.OmissionLeading
