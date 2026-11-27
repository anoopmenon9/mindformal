import MindFormal.Tools.RetellingSeparation.SmoothStep
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section

theorem exp_neg_ten {a : ℝ} (ha : 10 ≤ a) :
    Real.exp (-a) ≤ (1/2 : ℝ)^10 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (2 : ℝ)^10 ≤ Real.exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) h1 10
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] using h
  calc
    _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/2 : ℝ)^10 := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2^10) h10
      simpa only [one_div,inv_pow] using h

theorem exp_neg_three_hundred {a : ℝ} (ha : 300 ≤ a) :
    Real.exp (-a) ≤ (1/2 : ℝ)^300 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h300 : (2 : ℝ)^300 ≤ Real.exp 300 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) h1 300
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] using h
  calc
    _ ≤ Real.exp (-300) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/2 : ℝ)^300 := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2^300) h300
      simpa only [one_div,inv_pow] using h

theorem exp_neg_ninety {a : ℝ} (ha : 90 ≤ a) :
    Real.exp (-a) ≤ (1/2 : ℝ)^90 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h90 : (2 : ℝ)^90 ≤ Real.exp 90 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) h1 90
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] using h
  calc
    _ ≤ Real.exp (-90) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/2 : ℝ)^90 := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2^90) h90
      simpa only [one_div,inv_pow] using h

end
end MindFormal.RetellingSeparation
