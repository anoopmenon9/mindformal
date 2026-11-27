import Mathlib
set_option linter.style.header false

/-! Analytic estimates for the odd-cosine absorbing-interval series.
This module deliberately makes no identification with Brownian path probabilities. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Filter Topology
open scoped BigOperators

/-- 02.20 / 03.19: the dimensionless positive-horizon spectral parameter.
Only positive-radius uses are assigned a probabilistic meaning. -/
def ell (H r : ℝ) : ℝ := Real.pi ^ 2 * H / (8 * r ^ 2)

/-- 02.20 / 03.19: the positive magnitude of the m-th odd-cosine survival
coefficient, at a specified dimensionless spectral parameter. -/
def magnitude (a : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-((2 * (m : ℝ) + 1) ^ 2) * a) / (2 * (m : ℝ) + 1)

/-- 02.20 / 03.19: the analytic cosine-series expression, without a supplied
Brownian identification. Its convergence and two-term bound are proved below. -/
def survivalSeries (a : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' m : ℕ, (-1 : ℝ) ^ m * magnitude a m

/-- 02.20 / 03.19: the printed two-term numerical factor, before squaring
and multiplying across coordinates in the translated-tube bound. -/
def lowerFactor (a : ℝ) : ℝ :=
  (4 / Real.pi) * (Real.exp (-a) - Real.exp (-9 * a) / 3)

/-- 02.20 / 03.19: positive horizon and radius give a strictly positive
spectral parameter; the zero-horizon case is handled by the path-event module. -/
theorem ell_pos {H r : ℝ} (hH : 0 < H) (hr : 0 < r) : 0 < ell H r := by
  unfold ell
  positivity

/-- 02.20 / 03.19: each absolute odd-cosine survival coefficient is positive,
including at zero spectral parameter. No path probability is inferred. -/
theorem magnitude_pos (a : ℝ) (m : ℕ) : 0 < magnitude a m := by
  unfold magnitude
  positivity

/-- 02.20 / 03.19: nonnegative spectral parameter makes the coefficient
magnitudes decrease with the integer index, which justifies alternating bounds. -/
theorem magnitude_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (magnitude a) := by
  intro m n hmn
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hn : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hs : (2 * (m : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    nlinarith
  apply div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hs ha])) hm
  linarith

/-- 02.20 / 03.19: a nonnegative spectral parameter gives a geometric
majorant for every coefficient. Strict positivity makes that majorant summable
in the later absolute-convergence theorem. -/
theorem magnitude_le_geometric {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    magnitude a m ≤ (Real.exp (-a)) ^ m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd : 1 ≤ 2 * (m : ℝ) + 1 := by linarith
  have hs : (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
  calc
    magnitude a m ≤ Real.exp (-((2 * (m : ℝ) + 1) ^ 2) * a) := by
      unfold magnitude
      exact div_le_self (Real.exp_pos _).le hd
    _ ≤ Real.exp ((m : ℝ) * (-a)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hs ha])
    _ = _ := Real.exp_nat_mul (-a) m

/-- 02.20 / 03.19: the odd-cosine coefficient magnitudes are summable for
positive spectral parameter; this proves absolute, rather than merely formal,
convergence of the displayed series at every positive horizon. -/
theorem summable_magnitude {a : ℝ} (ha : 0 < a) : Summable (magnitude a) := by
  apply Summable.of_nonneg_of_le (fun m ↦ (magnitude_pos a m).le)
    (magnitude_le_geometric ha.le)
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))

/-- 02.20 / 03.19: the complete alternating survival expression is absolutely
summable for a positive spectral parameter. This is an analytic assertion only. -/
theorem summable_survival {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * magnitude a m) :=
  (summable_magnitude ha).alternating

/-- 02.20 / 03.19: decreasing alternating terms bound the analytic survival
series below by its first two terms, with the source's exact 1/3 coefficient. -/
theorem lowerFactor_le_series {a : ℝ} (ha : 0 < a) :
    lowerFactor a ≤ survivalSeries a := by
  have h := (magnitude_antitone ha.le).alternating_series_le_tendsto
    (summable_magnitude ha).tendsto_alternating_series_tsum 1
  have he : magnitude a 0 - magnitude a 1 ≤
      ∑' m : ℕ, (-1 : ℝ) ^ m * magnitude a m := by
    simpa only [show 2 * 1 = (2 : ℕ) from rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, add_zero, zero_add, pow_zero, one_mul, pow_one,
      neg_one_mul, sub_eq_add_neg] using h
  have he0 : magnitude a 0 = Real.exp (-a) := by simp [magnitude]
  have he1 : magnitude a 1 = Real.exp (-9 * a) / 3 := by norm_num [magnitude]
  unfold lowerFactor survivalSeries
  rw [he0, he1] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- 02.20 / 03.19: the exact printed two-term factor is strictly positive
for positive spectral parameter, without claiming it is a Brownian probability. -/
theorem lowerFactor_pos {a : ℝ} (ha : 0 < a) : 0 < lowerFactor a := by
  have he : Real.exp (-9 * a) ≤ Real.exp (-a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp : 0 < Real.exp (-a) := Real.exp_pos _
  unfold lowerFactor
  apply mul_pos (by positivity)
  linarith

/-- 02.20 / 03.19: positivity of the convergent analytic series follows
from the strict two-term bound, pending its separate Brownian identification. -/
theorem survivalSeries_pos {a : ℝ} (ha : 0 < a) : 0 < survivalSeries a :=
  (lowerFactor_pos ha).trans_le (lowerFactor_le_series ha)

end
end MindFormal.BrownianAbsorption
