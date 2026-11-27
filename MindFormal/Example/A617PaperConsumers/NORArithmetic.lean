import MindFormal.Example.A617PaperConsumers.NORCoefficients
import MindFormal.Example.PageBankArithmetic

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section

def relationScale (k : ℕ) : ℝ := 5 * (103 / 100 : ℝ) ^ k
def inputScale (N k : ℕ) : ℝ := 100 * N ^ 2 * (1 + relationScale k)

theorem relationScale_ge (k : ℕ) : 5 ≤ relationScale k := by
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 103 / 100) (n := k)
  dsimp [relationScale]; linarith

/-- The full stopped writer bill in CO1.21, uniformly for all N≥5 and
R≥5, including the original relation innovation. -/
theorem stopped_writer_bill {N : ℕ} (hN : 5 ≤ N) {R : ℝ} (hR : 5 ≤ R) :
    (1 / 5 : ℝ) * ((1 / 100) / N ^ 2 * ((1 / 100) *
      (10 * (100 * N ^ 2 * (1 + R)) + 2 / 10000 + N * ((103 / 100) * R)) +
        (99 / 100) * (1 + (103 / 100) * R))) + 1 / 1000 ≤
      21080 / 1000000 + (20086 / 1000000) * R := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hc : (1980004 / 1000000000 : ℝ) ≤ (80 / 1000000) * N ^ 2 := by
    nlinarith [sq_nonneg ((N : ℝ) - 5)]
  have hs : (20394 / 10000000 : ℝ) + (206 / 10000000) * N ≤ (86 / 1000000) * N ^ 2 := by
    nlinarith [sq_nonneg ((N : ℝ) - 5)]
  have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ R by linarith)
  have heq : (1 / 5 : ℝ) * ((1 / 100) / N ^ 2 * ((1 / 100) *
      (10 * (100 * N ^ 2 * (1 + R)) + 2 / 10000 + N * ((103 / 100) * R)) +
        (99 / 100) * (1 + (103 / 100) * R))) + 1 / 1000 =
      ((21 / 1000) * N ^ 2 + (1 / 50) * R * N ^ 2 + 1980004 / 1000000000 +
        ((206 / 10000000) * N + 20394 / 10000000) * R) / N ^ 2 := by
    field_simp [hn0.ne']; ring
  rw [heq, div_le_iff₀ (sq_pos_of_pos hn0)]
  nlinarith [hc, hmul]

theorem stopped_writer_slack {R : ℝ} (hR : 5 ≤ R) :
    (21080 / 1000000 : ℝ) + (20086 / 1000000) * R < (3 / 100) * R := by
  linarith

/-- Raw recurrence plus both primary ports, all focus and all values
remain below the source's dimension-scaled allowance. -/
theorem raw_allowance {N : ℕ} (hN : 5 ≤ N) {R : ℝ} (hR : 5 ≤ R) :
    N * ((103 / 100 : ℝ) * R) + 1 + 2 / 10000 <
      ((12 / 1000) / N) * (100 * N ^ 2 * (1 + R)) := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  rw [show ((12 / 1000 : ℝ) / N) * (100 * N ^ 2 * (1 + R)) = (6 / 5 : ℝ) * N * (1 + R) by
    field_simp [hn0]; ring]
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ R by linarith)]

theorem terminal_activity_numbers :
    (9 / 10 : ℝ) + (1 / 100) * Real.exp (-20) + 4 / 1000 < 91 / 100 ∧
    (367999999 / 1000000000 : ℝ) < (37 / 100) * (1 - Real.exp (-20)) - 2 / 1000 ∧
    (91 / 100 : ℝ) * Real.exp (-20) + 4 / 1000 < 4000002 / 1000000000 := by
  have he : Real.exp (-20) < (21 / 10000000000 : ℝ) := by
    have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 20
    have heq : Real.exp (-20) = Real.exp (-1) ^ 20 := by
      rw [ ← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact h.trans_lt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem block_linear_envelope {R h : ℝ} (hR : 5 ≤ R) (hh : h ≤ 1 / 5) :
    (R + 1 / 1000) * Real.exp ((1 / 1000) * h) +
      ((1 / 10) * (1 + R) + 4 / 10000) * (Real.exp ((1 / 1000) * h) - 1) / (1 / 1000) <
      (103 / 100) * R := by
  have he : Real.exp ((1 / 1000) * h) ≤ (5000 / 4999 : ℝ) := by
    apply (Real.exp_le_exp.mpr (show (1 / 1000) * h ≤ (1 / 5000 : ℝ) by linarith)).trans
    convert Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 5000)
      (by norm_num : (1 / 5000 : ℝ) < 1) using 1
    norm_num
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ R + 1 / 1000 + 100 * (1 + R) + 4 / 10 by linarith)
  nlinarith

theorem header_linear_envelope {h : ℝ} (hh : h ≤ 1 / 100) :
    (1 / 1000) * Real.exp ((1 / 1000) * h) +
      (6 + 4 / 10000) * (Real.exp ((1 / 1000) * h) - 1) / (1 / 1000) < (1 / 10 : ℝ) := by
  have he : Real.exp ((1 / 1000) * h) ≤ (100000 / 99999 : ℝ) := by
    apply (Real.exp_le_exp.mpr (show (1 / 1000) * h ≤ (1 / 100000 : ℝ) by linarith)).trans
    convert Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      (by norm_num : (1 / 100000 : ℝ) < 1) using 1
    norm_num
  linarith

end
end MindFormal.A617PaperConsumers.Moving.NOR
