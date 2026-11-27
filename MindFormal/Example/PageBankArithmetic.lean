import MindFormal.Example.PageBankBounds
set_option linter.style.header false

/-! Exact arithmetic for PG1.14c–d. Decimal thresholds below denote rationals;
exponential estimates are proved using the pinned library, not numerical oracles. -/
namespace MindFormal.PageBank
noncomputable section

theorem exp_neg_one_bound : Real.exp (-1) < (3679 / 10000 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

theorem exp_neg_ten_bound : Real.exp (-10) < (1 / 20000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_bound.le 10
  have he : Real.exp (-10) = Real.exp (-1) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

theorem exp_neg_twenty_bound : Real.exp (-20) < (1 / 100000000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-10)).le exp_neg_ten_bound.le 2
  have he : Real.exp (-20) = Real.exp (-10) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

/-- The PG1.14c comparison function, with the exact coefficients. -/
def relationEnvelope (R : ℝ) : ℝ :=
  (R + 1 / 1000) * Real.exp (51 / 25000) +
    ((1 + R) / 10 + 99003 / 10000000) *
      (Real.exp (51 / 25000) - 1) / (51 / 5000)

/-- The printed uniform slack and slope difference hold for every R≥5. -/
theorem relationEnvelope_slack {R : ℝ} (hR : 5 ≤ R) :
    relationEnvelope R < (103 / 100) * R - 1654 / 100000 -
      (791 / 100000) * (R - 5) := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 51 / 25000) (by norm_num : (51 / 25000 : ℝ) < 1)
  norm_num at he
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ R + 1 / 1000 + ((1 + R) / 10 + 99003 / 10000000) / (51 / 5000) by
      linarith)
  dsimp [relationEnvelope]
  nlinarith

theorem relationEnvelope_lt {R : ℝ} (hR : 5 ≤ R) :
    relationEnvelope R < (103 / 100) * R := by
  have h := relationEnvelope_slack hR
  linarith

/-- The zero-start header's sharper forcing uses max input 600, not 6000. -/
theorem header_relation_number :
    (1 / 1000 : ℝ) * Real.exp (51 / 500000) +
      (600 / 10000 + 99003 / 10000000) *
        (Real.exp (51 / 500000) - 1) / (51 / 5000) < 7 / 1000 := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 51 / 500000) (by norm_num : (51 / 500000 : ℝ) < 1)
  norm_num at he
  linarith

theorem raw_allowance {R : ℝ} (hR : 5 ≤ R) :
    3 * ((103 / 100) * R) + 1 / 250 < (31 / 1000) * (100 * (1 + R)) := by
  linarith

/-- The three printed lower targets and the worst wrong share, exactly. -/
theorem target_numbers :
    (7852 / 10000 : ℝ) < (1 - 31 / 1000) / (1 / 600 + 1 + 3 * (31 / 1000)) - 1 / 10 ∧
    (7985 / 10000 : ℝ) < (10 - 31 / 1000) / (1 / 600 + 11 + 3 * (31 / 1000)) - 1 / 10 ∧
    (3725 / 10000 : ℝ) < (10 - 31 / 1000) / (1 / 600 + 21 + 3 * (31 / 1000)) - 1 / 10 ∧
    (1031 / 1000 : ℝ) / (11 - 2 * (31 / 1000)) < 1 / 10 := by
  norm_num

/-- Every printed header, focus and terminal score margin is strict. -/
theorem score_numbers :
    (489 / 1000 : ℝ) < (78 / 100) * (1 - Real.exp (-1)) - 4 / 1000 ∧
    (3679 / 10000 : ℝ) < (37 / 100) * (1 - Real.exp (-10)) - 2 / 1000 ∧
    (3659 / 10000 : ℝ) < (37 / 100) * (1 - Real.exp (-10)) - 4 / 1000 ∧
    (3639 / 10000 : ℝ) < (37 / 100) * (1 - Real.exp (-20)) - 4 / 1000 ∧
    (91 / 100 : ℝ) * Real.exp (-20) + 4 / 1000 < 5 / 1000 := by
  have h1 := exp_neg_one_bound
  have h10 := exp_neg_ten_bound
  have h20 := exp_neg_twenty_bound
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The endpoint activity has the strict re-entry margin used by the induction. -/
theorem activity_terminal_number :
    (9 / 10 : ℝ) + (1 / 100) * Real.exp (-20) + 2 / 1000 < 903 / 1000 := by
  linarith [exp_neg_twenty_bound]

end
end MindFormal.PageBank
