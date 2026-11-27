import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Real
open scoped BigOperators

/-- The convergent series used in RC10.13; indexing starts at one. -/
def polylog (s z : ℝ) : ℝ := ∑' n : ℕ, z ^ (n + 1) / (n + 1 : ℝ) ^ s

theorem polylog_summable {s z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hs : 0 ≤ s) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / (n + 1 : ℝ) ^ s) := by
  have hg : Summable (fun n : ℕ ↦ z ^ (n + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hz0 hz1).mul_left z
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ div_le_self (by positivity)
      (Real.one_le_rpow (by have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) hs)) hg

/-- A mean-value estimate on [1,1+y] supplies the real-exponent
Bernoulli remainder, including every positive shape p. -/
theorem negative_power_remainder {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    0 ≤ 1 - (1 + y) ^ (-p) ∧ 1 - (1 + y) ^ (-p) ≤ p * y := by
  have hd (x : ℝ) (hx : x ∈ Icc 1 (1 + y)) :
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (-p))
        (-p * x ^ (-p - 1)) (Icc 1 (1 + y)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Ico 1 (1 + y)) : ‖-p * x ^ (-p - 1)‖ ≤ p := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    exact mul_le_of_le_one_right hp.le
      (Real.rpow_le_one_of_one_le_of_nonpos hx.1 (by linarith))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (1 + y)
    (show 1 + y ∈ Icc 1 (1 + y) from ⟨by linarith, le_rfl⟩)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + y by linarith)
    (show -p ≤ 0 by linarith)
  simp only [Real.one_rpow, Real.norm_eq_abs, add_sub_cancel_left] at hm
  exact ⟨sub_nonneg.mpr hle, (le_abs_self (1 - (1 + y) ^ (-p))).trans
    (by rwa [abs_sub_comm] at hm)⟩

/-- The Gamma Laplace term differs from its unshifted power by a
positive first-order remainder. This is a proved estimate, not an
asymptotic hypothesis. -/
theorem shifted_power_remainder {p b r : ℝ} (hp : 0 < p) (hb : 0 < b) (hr : 0 < r) :
    0 ≤ (b / r) ^ p - (b / (b + r)) ^ p ∧
      (b / r) ^ p - (b / (b + r)) ^ p ≤ p * b ^ (p + 1) / r ^ (p + 1) := by
  have hbase : 0 < 1 + b / r := by positivity
  have hf : (b / (b + r)) ^ p = (b / r) ^ p * (1 + b / r) ^ (-p) := by
    rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv,
      ← Real.div_rpow (div_pos hb hr).le hbase.le]
    congr 1
    field_simp
    ring
  have h := negative_power_remainder hp (div_pos hb hr).le
  have he : (b / r) ^ p * (p * (b / r)) = p * b ^ (p + 1) / r ^ (p + 1) := by
    rw [Real.div_rpow hb.le hr.le, Real.rpow_add hb, Real.rpow_add hr]
    simp only [Real.rpow_one]
    ring
  rw [hf]
  constructor
  · nlinarith [mul_nonneg (Real.rpow_nonneg (div_pos hb hr).le p) h.1]
  · calc
      _ = (b / r) ^ p * (1 - (1 + b / r) ^ (-p)) := by ring
      _ ≤ (b / r) ^ p * (p * (b / r)) :=
        mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg (div_pos hb hr).le p)
      _ = _ := he

end
end MindFormal.A695LearningValue
