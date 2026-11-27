import MindFormal.Tools.BrownianOccupation.Carry
set_option linter.style.header false

/-! Explicit long deterministic blocks, with a summable Brownian carry
cost and a vanishing entering-time/final-time ratio. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Filter Topology
open scoped NNReal

/-- Each block has length `2^n` times its entering time. -/
def blockTime : ℕ → ℝ≥0
  | 0 => 1
  | n + 1 => blockTime n + 2 ^ n * blockTime n

theorem blockTime_pos (n : ℕ) : 0 < blockTime n := by
  induction n with
  | zero => norm_num [blockTime]
  | succ n hn => exact hn.trans_le le_self_add

theorem blockTime_strictMono : StrictMono blockTime := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_add_of_pos_right _ (mul_pos (pow_pos (by norm_num) _) (blockTime_pos n))

theorem blockTime_length (n : ℕ) : blockTime (n + 1) - blockTime n =
    2 ^ n * blockTime n := by simp only [blockTime, add_tsub_cancel_left]

theorem blockTime_carry_ratio (n : ℕ) :
    (blockTime n : ℝ) / (blockTime (n + 1) - blockTime n : ℝ≥0) = (1 / 2 : ℝ) ^ n := by
  rw [blockTime_length]
  push_cast
  have hne : (blockTime n : ℝ) ≠ 0 := by exact_mod_cast (blockTime_pos n).ne'
  simp only [one_div_pow]
  field_simp

theorem blockTime_carry_summable : Summable (fun n ↦
    (blockTime n : ℝ) / (blockTime (n + 1) - blockTime n : ℝ≥0)) := by
  simp_rw [blockTime_carry_ratio]
  exact summable_geometric_of_abs_lt_one (by norm_num)

theorem blockTime_ge (n : ℕ) : (n : ℝ≥0) + 1 ≤ blockTime n := by
  induction n with
  | zero => norm_num [blockTime]
  | succ n hn =>
    have hb : (1 : ℝ≥0) ≤ blockTime n := by
      exact (le_add_of_nonneg_left (by positivity)).trans hn
    have hp : (1 : ℝ≥0) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℝ≥0) ≤ 2 ^ n * blockTime n := one_le_mul_of_one_le_of_one_le hp hb
    simp only [blockTime, Nat.cast_add, Nat.cast_one]
    linarith

theorem blockTime_tendsto : Tendsto (fun n ↦ (blockTime n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (show (n : ℝ≥0) ≤ blockTime n from (le_self_add).trans (blockTime_ge n))

theorem blockTime_ratio_tendsto_zero :
    Tendsto (fun n ↦ (blockTime n : ℝ) / blockTime (n + 1)) atTop (𝓝 0) := by
  have heq (n) : (blockTime n : ℝ) / blockTime (n + 1) =
      ((1 / 2 : ℝ) ^ n) / ((1 / 2 : ℝ) ^ n + 1) := by
    have hne : (blockTime n : ℝ) ≠ 0 := by exact_mod_cast (blockTime_pos n).ne'
    change (blockTime n : ℝ) / (blockTime n + 2 ^ n * blockTime n : ℝ≥0) = _
    push_cast
    rw [div_pow]
    field_simp
    ring
  simp_rw [heq]
  convert (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).div
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).add_const 1)
    (by norm_num : (0 : ℝ) + 1 ≠ 0) using 1
  norm_num

end
end MindFormal.BrownianOccupation
