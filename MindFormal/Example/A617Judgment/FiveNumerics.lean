import MindFormal.Example.A617Judgment.FiveSupport
set_option linter.style.header false

/-! Rationally checked exponential margins in the printed J15 certificate. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section

theorem exp_half_upper : Real.exp (-(1 / 2:ℝ)) < 60653066 / 100000000 := by
  have h := Real.exp_bound (x := -(1 / 2:ℝ)) (by norm_num) (n := 12) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith [(abs_le.mp h).2]

theorem exp_five_halves_upper : Real.exp (-(5 / 2:ℝ)) < 82086 / 1000000 := by
  have he : Real.exp (-(5 / 2:ℝ)) = Real.exp (-(1 / 2:ℝ))^5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_upper.le 5).trans_lt (by norm_num)

theorem reference_numeric :
    418857 / 1000000 < (1-Real.exp (-(5 / 2:ℝ)))*
      ((3 / 8)*Real.exp (-(5 / 2:ℝ))+20 / 47) := by
  have hu := exp_five_halves_upper
  have hs := pow_le_pow_left₀ (Real.exp_pos (-(5 / 2:ℝ))).le hu.le 2
  nlinarith only [hu,hs]

theorem failure_numeric : 80*Real.exp (-100:ℝ) < (3:ℝ)/10^42 := by
  have he10 : Real.exp (-10:ℝ) = Real.exp (-(1 / 2:ℝ))^20 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hb10 : Real.exp (-10:ℝ) ≤ (454:ℝ)/10000000 := by
    rw [he10]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_upper.le 20).trans (by norm_num)
  have he100 : Real.exp (-100:ℝ) = Real.exp (-10:ℝ)^10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he100]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hb10 10
  nlinarith only [hp]

end
end MindFormal.A617Judgment.FiveContent
