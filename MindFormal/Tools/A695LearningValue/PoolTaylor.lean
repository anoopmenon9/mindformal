import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A695LearningValue

/-- An explicit remainder for a share with a moving numerator and complete pool. -/
theorem pool_ratio_error {ρ S P B B₀ L : ℝ} (hρ : 0 ≤ ρ)
    (hS : 0 ≤ S ∧ S ≤ 1) (hP : 5 ≤ P ∧ P ≤ 5 + 12 * ρ)
    (hB : |B - B₀| ≤ 120 * ρ ^ 2) (hB₀ : |B₀| ≤ ρ)
    (hS₀ : |S - 13 / 20| ≤ 9 * ρ) (hL : L = (13 / 20) * B₀ / 25) :
    |S * B / (5 * P) - L| ≤ 10 * ρ ^ 2 := by
  have hSabs : |S| ≤ 1 := by rw [abs_of_nonneg hS.1]; exact hS.2
  have hA : |S * (B - B₀)| ≤ 120 * ρ ^ 2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hSabs hB (abs_nonneg (B - B₀)) (by norm_num : (0 : ℝ) ≤ 1)]
  have hC : |(S - 13 / 20) * B₀| ≤ 9 * ρ ^ 2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hS₀ hB₀ (abs_nonneg B₀) (by positivity : 0 ≤ 9 * ρ)]
  have hn : |S * B - 25 * L| ≤ 129 * ρ ^ 2 := by
    have he : S * B - 25 * L = S * (B - B₀) + (S - 13 / 20) * B₀ := by rw [hL]; ring
    rw [he]
    linarith [abs_add_le (S * (B - B₀)) ((S - 13 / 20) * B₀)]
  have hLabs : |L| ≤ ρ := by
    rw [hL,abs_div,abs_mul]
    norm_num
    nlinarith
  have hPabs : |25 - 5 * P| ≤ 60 * ρ := by
    rw [abs_of_nonpos (by linarith : 25 - 5 * P ≤ 0)]
    linarith [hP.2]
  have hd : |(25 - 5 * P) * L| ≤ 60 * ρ ^ 2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hPabs hLabs (abs_nonneg L) (by positivity : 0 ≤ 60 * ρ)]
  have hp : P ≠ 0 := by linarith [hP.1]
  have he : (S * B / (5 * P) - L) * (5 * P) =
      (S * B - 25 * L) + (25 - 5 * P) * L := by field_simp; ring
  have hh : |(S * B / (5 * P) - L) * (5 * P)| ≤ 189 * ρ ^ 2 := by
    rw [he]
    linarith [abs_add_le (S * B - 25 * L) ((25 - 5 * P) * L)]
  rw [abs_mul,abs_of_pos (by linarith [hP.1] : 0 < 5 * P)] at hh
  nlinarith [mul_nonneg (abs_nonneg (S * B / (5 * P) - L))
    (show 0 ≤ 5 * P - 25 by linarith [hP.1]),sq_nonneg ρ]

end MindFormal.A695LearningValue
