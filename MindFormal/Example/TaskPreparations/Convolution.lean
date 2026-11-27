import MindFormal.Example.TaskPreparations.References
import MindFormal.Tools.DampedHistory
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

/-! The unit-rate convolution and numerical Grönwall budget used by MT18.1.
These are estimates on the printed reference functions, not run assumptions. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

theorem reference_convolution (x T : ℝ → ℝ) (hT : Continuous T)
    (hd : ∀ t, HasDerivAt x (T t - x t) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = expConv 1 (x 0) T t := by
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  have he := damped_history (by norm_num : (0 : ℝ) < 1) ht x (fun _ ↦ 0) T
    hx.continuousOn continuous_const.continuousOn rfl (hT.intervalIntegrable _ _) ?_
  · simpa using he
  intro a b _ hab _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc a b) ↦ hd s) ((hT.sub hx).intervalIntegrable a b)
  simpa using hi.symm

theorem transfer_budget {t : ℝ} (ht : t ≤ 10) :
    (4 + 5000000) * tiny * Real.exp (7 / 2 * t) < 1 / 10 ^ 55 := by
  have hpow : Real.exp 35 ≤ (3 : ℝ) ^ 35 := by
    calc
      Real.exp 35 = Real.exp 1 ^ (35 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ 3 ^ (35 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  have he : Real.exp (7 / 2 * t) ≤ 3 ^ (35 : ℕ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hpow
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (4 + 5000000 : ℝ) * tiny by exact mul_nonneg (by norm_num) tiny_pos.le)
  have hb : (4 + 5000000 : ℝ) * tiny * 3 ^ (35 : ℕ) < 1 / 10 ^ 55 := by
    norm_num [tiny]
  exact hm.trans_lt hb

theorem score_budget : 1 / (10 : ℝ) ^ 55 + 2 * (2001 * tiny) < 1 / 1000000 := by
  norm_num [tiny]

end
end MindFormal.TaskPreparations
