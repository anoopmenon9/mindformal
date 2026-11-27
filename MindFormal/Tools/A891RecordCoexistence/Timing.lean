import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence.Timing
noncomputable section

def level (b : Bool) : ℝ := if b then 4 else 2
def latency (b : Bool) : ℝ := -Real.log (1-1/level b)
def cut : ℝ := (latency true+latency false)/2

theorem level_bounds (b : Bool) : 0 < level b ∧ level b ≤ 4 := by
  cases b <;> norm_num [level]

theorem latency_bounds (b : Bool) : 0 < latency b ∧ latency b < 1 := by
  have hp : 0 < 1-1/level b := by cases b <;> norm_num [level]
  have hq : 1-1/level b < 1 := by cases b <;> norm_num [level]
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have hlow : Real.exp (-1) < 1-1/level b := by
    cases b <;> norm_num [level] <;> linarith
  have hl := Real.log_neg hp hq
  have hr := Real.log_lt_log (Real.exp_pos (-1)) hlow
  rw [Real.log_exp] at hr
  constructor <;> dsimp [latency] <;> linarith

theorem at_latency (b : Bool) : level b*(1-Real.exp (-latency b)) = 1 := by
  have hp : 0 < 1-1/level b := by cases b <;> norm_num [level]
  rw [show -latency b = Real.log (1-1/level b) by simp [latency], Real.exp_log hp]
  cases b <;> norm_num [level]

theorem before_latency (b : Bool) {t : ℝ} (ht : t < latency b) :
    level b*(1-Real.exp (-t)) < 1 := by
  have h := Real.exp_lt_exp.mpr (neg_lt_neg ht)
  calc
    _ < level b*(1-Real.exp (-latency b)) :=
      mul_lt_mul_of_pos_left (by linarith) (level_bounds b).1
    _ = 1 := at_latency b

theorem ordered : latency true < cut ∧ cut < latency false := by
  have hl : latency true < latency false := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1/2:ℝ) < 3/4)
    norm_num [latency, level] at *
    linarith
  constructor <;> dsimp [cut] <;> linarith

theorem decode (b : Bool) : (if latency b < cut then true else false) = b := by
  cases b
  · exact ite_eq_right (not_lt.mpr ordered.2.le)
  · exact ite_eq_left ordered.1

end
end MindFormal.A891RecordCoexistence.Timing
