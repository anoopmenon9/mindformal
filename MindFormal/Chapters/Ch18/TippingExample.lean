import MindFormal.Chapters.Ch18.TippingBar
set_option linter.style.header false

namespace MindFormal.Tipping
noncomputable section

/-- RM1.20's numerical example, with exact switching loads. -/
theorem example_loads : enter 5 (1 / 20) (1 / 100) = 3 / 20 ∧
    leave 5 (1 / 20) (5 / 2) (1 / 100) = 623 / 40 - 10 * Real.sqrt (123 / 80) := by
  constructor
  · norm_num [enter]
  · have hq : Q 5 (1 / 20) (5 / 2) (1 / 100) = Real.sqrt (123 / 80) := by
      unfold Q
      congr 1
      norm_num
    rw [leave, hq]
    ring

/-- Rational enclosures verify the displayed fold activity, its margin above
1/50, and the claimed ratio of switching loads without numerical axioms. -/
theorem example_bounds :
    (4919 / 100000 : ℝ) < fold 5 (1 / 20) (5 / 2) (1 / 100) ∧
    fold 5 (1 / 20) (5 / 2) (1 / 100) < 4921 / 100000 ∧
    (1 / 50 : ℝ) < fold 5 (1 / 20) (5 / 2) (1 / 100) ∧
    (1 / 22 : ℝ) < enter 5 (1 / 20) (1 / 100) / leave 5 (1 / 20) (5 / 2) (1 / 100) ∧
    enter 5 (1 / 20) (1 / 100) / leave 5 (1 / 20) (5 / 2) (1 / 100) < 1 / 21 := by
  have hq : Q 5 (1 / 20) (5 / 2) (1 / 100) = Real.sqrt (123 / 80) := by
    unfold Q
    congr 1
    norm_num
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 123 / 80 by norm_num)
  have hn := Real.sqrt_nonneg (123 / 80 : ℝ)
  have hlo : (12399 / 10000 : ℝ) < Real.sqrt (123 / 80) := by nlinarith
  have hhi : Real.sqrt (123 / 80 : ℝ) < 124 / 100 := by nlinarith
  have hf : fold 5 (1 / 20) (5 / 2) (1 / 100) =
      2 / 25 * Real.sqrt (123 / 80) - 1 / 20 := by rw [fold, hq]; ring
  have hl : 0 < leave 5 (1 / 20) (5 / 2) (1 / 100) := by
    rw [example_loads.2]
    linarith
  rw [hf]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hl, example_loads.1, example_loads.2]
    linarith
  · rw [div_lt_iff₀ hl, example_loads.1, example_loads.2]
    linarith

end
end MindFormal.Tipping
