import MindFormal.Tools.RetellingSeparation.ConvolutionLead
import MindFormal.Tools.RedundantPrice.Held
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open RetellingSeparation

def pulse (a c t : ℝ) : ℝ := c - Page.stepJump a c t

theorem pulse_integrable (a c t : ℝ) : IntervalIntegrable (pulse a c) volume 0 t :=
  intervalIntegrable_const.sub (Page.stepJump_integrable a c 0 t)

theorem pulse_convolution {a c t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    expConv 1 0 (pulse a c) t =
      c * (1 - Real.exp (-t)) -
        if a < t then c * (1 - Real.exp (-(t-a))) else 0 := by
  have he := expConv_sub_exact (ν:=1) (x:=0) (y:=0)
    (f:=fun _ : ℝ ↦ c) intervalIntegrable_const (Page.stepJump_integrable a c 0 t)
  simp only [sub_zero] at he
  unfold pulse
  rw [← he,RedundantPrice.convolution_held (by norm_num),
    Page.expConv_stepJump (by norm_num) ha ht]
  simp [RedundantPrice.held]
  ring

theorem pulse_convolution_le {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    expConv 1 0 (pulse a c) t ≤ c * (1 - Real.exp (-a)) := by
  rw [pulse_convolution ha ht]
  split_ifs with hat
  · have he : Real.exp (-t) = Real.exp (-(t-a)) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := Real.exp_le_one_iff.mpr (by linarith : -(t-a) ≤ 0)
    have h2 := Real.exp_le_one_iff.mpr (by linarith : -a ≤ 0)
    rw [he]
    nlinarith [mul_nonneg hc (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]
  · have he := Real.exp_le_exp.mpr (by linarith : -a ≤ -t)
    nlinarith

theorem exp_neg_one_lower : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) Real.exp_one_lt_three.le

theorem exp_neg_one_upper : Real.exp (-1) ≤ (2 / 5 : ℝ) := by
  rw [Real.exp_neg,← one_div]
  have hh : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 2) hh using 1; norm_num

theorem exp_neg_nine_tenths : Real.exp (-(9 / 10 : ℝ)) ≤ 1 / 2 := by
  have hh := Real.add_one_le_exp (9 / 20 : ℝ)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 29 / 20)
    (by linarith : (29 / 20 : ℝ) ≤ Real.exp (9 / 20)) 2
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ Real.exp (9 / 10))

theorem exp_neg_thirteen_tenths : (1 / 4 : ℝ) ≤ Real.exp (-(13 / 10 : ℝ)) := by
  have hh := Real.add_one_le_exp (-(13 / 160 : ℝ))
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 147 / 160)
    (by linarith : (147 / 160 : ℝ) ≤ Real.exp (-(13 / 160))) 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

theorem expConv_start (ν x t : ℝ) (f : ℝ → ℝ) :
    expConv ν x f t = Real.exp (-ν*t)*x + expConv ν 0 f t := by
  simp only [expConv,zero_add]
  ring

theorem exp_neg_ninety_nine_hundredths : Real.exp (-(99 / 100 : ℝ)) ≤ 2 / 5 := by
  have hh := Real.add_one_le_exp (99 / 1600 : ℝ)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1699 / 1600)
    (by linarith : (1699 / 1600 : ℝ) ≤ Real.exp (99 / 1600)) 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,← one_div]
  have hb : (5 / 2 : ℝ) ≤ Real.exp (99 / 100) := by linarith
  convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 2) hb using 1; norm_num

end
end MindFormal.A617Judgment
