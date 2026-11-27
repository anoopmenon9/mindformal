import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
open scoped BigOperators

/-- Full two-content III has maximum row norm below 2.5 on the printed
activity/trace box. Both the presence and its D4 derivative are retained. -/
theorem pool_value_matrix_bound (x r v : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 451 / 500)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 451 / 500)
    (hx1 : x 1 ≤ 1 / 500) (hr1 : r 1 ≤ 1 / 500) (i : Fin 2) :
    |r i * ∑ j, (x j - 2 * r j) * v j| ≤ 5 / 2 * ‖v‖ := by
  have hc0 : |x 0 - 2 * r 0| ≤ 1353 / 500 := by
    have := abs_sub (x 0) (2 * r 0)
    rw [abs_of_nonneg (hx 0).1, abs_of_nonneg (mul_nonneg (by norm_num) (hr 0).1)] at this
    linarith [(hx 0).2, (hr 0).2]
  have hc1 : |x 1 - 2 * r 1| ≤ 3 / 500 := by
    have := abs_sub (x 1) (2 * r 1)
    rw [abs_of_nonneg (hx 1).1, abs_of_nonneg (mul_nonneg (by norm_num) (hr 1).1)] at this
    linarith
  have hv (j : Fin 2) : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
  have hs : |∑ j, (x j - 2 * r j) * v j| ≤ 678 / 250 * ‖v‖ := by
    simp only [Fin.sum_univ_two]
    calc
      _ ≤ |(x 0 - 2 * r 0) * v 0| + |(x 1 - 2 * r 1) * v 1| := abs_add_le _ _
      _ ≤ (1353 / 500 : ℝ) * ‖v‖ + (3 / 500 : ℝ) * ‖v‖ := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hc0 (hv 0) (abs_nonneg _) (by norm_num))
          (mul_le_mul hc1 (hv 1) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  rw [abs_mul, abs_of_nonneg (hr i).1]
  calc
    _ ≤ (451 / 500 : ℝ) * (678 / 250 * ‖v‖) :=
      mul_le_mul (hr i).2 hs (abs_nonneg _) (by norm_num)
    _ ≤ _ := by nlinarith [norm_nonneg v]

end MindFormal.CompanionNoisePilot
