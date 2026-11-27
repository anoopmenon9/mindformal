import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot

theorem exp_five_halves_lt_thirteen : Real.exp (5 / 2) < 13 := by
  have h1 : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have hh : Real.exp (1 / 2) < 5 / 3 := by
    have he : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  calc
    Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ (11 / 4 : ℝ) * (11 / 4) * (5 / 3) := by gcongr
    _ < 13 := by norm_num

end MindFormal.CompanionNoisePilot
