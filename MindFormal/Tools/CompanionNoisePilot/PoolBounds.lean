import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot

/-- Both full-pool targets on the slightly enlarged proof box. The
receiver numerator is nonnegative after rectification; the same complete
pool is retained in each fraction. -/
theorem pool_targets {a p z : ℝ} (ha : 9 ≤ a) (hp : 49 / 50 * a ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ 181 / 200) :
    max (z / (1 + p + z) - 1 / 10) 0 = 0 ∧
      361 / 500 ≤ max (p / (1 + p + z) - 1 / 10) 0 := by
  have hp0 : 0 ≤ p := by linarith
  have hd : 0 < 1 + p + z := by linarith
  constructor
  · apply max_eq_right
    apply sub_nonpos.mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith
  · apply le_trans _ (le_max_left _ _)
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hd).mpr
    nlinarith

/-- The unopposed normalization is a diagnostic using the SAME positive
numerator, rather than a second run with a denominator removed. -/
theorem unopposed_pool_diagnostic {z : ℝ} (hz : 359 / 500 < z) :
    31 / 100 < z / (1 + z) - 1 / 10 := by
  have hd : 0 < 1 + z := by linarith
  apply lt_sub_iff_add_lt.mpr
  apply (lt_div_iff₀ hd).mpr
  linarith

/-- Both terms of II on the source row, uniformly for every fixed a≥9. -/
theorem source_writer_bound {a x r w pred q : ℝ} (ha : 9 ≤ a)
    (hx : 0 ≤ x) (hx' : x ≤ 451 / 500) (hr : 0 ≤ r) (hr' : r ≤ 451 / 500)
    (hw : |w| ≤ a / 100) (hpred : |pred| ≤ 181 / 20000 * a)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |(1 / 1000000 : ℝ) * ((1 / 2) * r * (a * q - pred) +
      (1 / 2) * x * (r - w))| ≤ (1 / 1000000 : ℝ) * (47 / 100 * a + 41 / 100) := by
  have haq : |a * q| ≤ a := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have he : |a * q - pred| ≤ (20181 / 20000 : ℝ) * a :=
    (abs_sub _ _).trans (by linarith)
  have hb : |r - w| ≤ 451 / 500 + a / 100 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hr]; linarith)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ |(1 / 2 : ℝ) * r * (a * q - pred)| + |(1 / 2 : ℝ) * x * (r - w)| :=
      abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (451 / 500) * ((20181 / 20000 : ℝ) * a) +
        (1 / 2 : ℝ) * (451 / 500) * (451 / 500 + a / 100) := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hr, abs_of_nonneg hx]
      exact add_le_add (mul_le_mul (by linarith) he (abs_nonneg _) (by norm_num))
        (mul_le_mul (by linarith) hb (abs_nonneg _) (by norm_num))
    _ ≤ _ := by nlinarith

/-- Receiver II remains small even on the enlarged first-exit walls. -/
theorem receiver_writer_bound {x r w pred : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 3 / 1000) (hr : 0 ≤ r) (hr' : r ≤ 451 / 500)
    (hw : |w| ≤ 1003 / 1000) (hpred : |pred| ≤ 181 / 200) :
    |(1 / 1000000 : ℝ) * ((1 / 2) * r * (-pred) +
      (1 / 2) * x * (r - w))| ≤ (42 / 100000000 : ℝ) := by
  have hb : |r - w| ≤ 381 / 200 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hr]; linarith)
  have he : |(1 / 2 : ℝ) * r * (-pred) + (1 / 2) * x * (r - w)| ≤ 42 / 100 := by
    calc
      _ ≤ |(1 / 2 : ℝ) * r * (-pred)| + |(1 / 2 : ℝ) * x * (r - w)| := abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (451 / 500) * (181 / 200) +
          (1 / 2 : ℝ) * (3 / 1000) * (381 / 200) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hr, abs_of_nonneg hx]
        exact add_le_add (mul_le_mul (by linarith) hpred (abs_nonneg _) (by norm_num))
          (mul_le_mul (by linarith) hb (abs_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
  linarith

end MindFormal.CompanionNoisePilot
