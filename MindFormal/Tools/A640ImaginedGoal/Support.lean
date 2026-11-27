import MindFormal.Tools.A640ImaginedGoal.Pool
import MindFormal.Tools.RedundantPrice.Held
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section

/-- MS5.2 with the entire rival pool and positive-part support retained. -/
theorem positive_support_iff {L e H g t : ℝ} (hH : 0 < H) (hg : 0 ≤ g)
    (ht : 0 < t) (hgt : g + t < 1) :
    t ≤ max (max (L + e) 0 / (H + max (L + e) 0) - g) 0 ↔
      (g + t) / (1 - g - t) * H - L ≤ e := by
  rw [support_iff (le_max_right _ _) hH ht]
  have ha : 0 < 1 - g - t := by linarith
  have hr : 0 < (g + t) * H := mul_pos (by linarith) hH
  constructor
  · intro h
    have hz : 0 < L + e := by
      by_contra hn
      rw [max_eq_right (not_lt.mp hn)] at h
      nlinarith
    rw [max_eq_left hz.le] at h
    have hh : (g + t) * H / (1 - g - t) ≤ L + e := (div_le_iff₀ ha).mpr (by nlinarith)
    have heq : (g + t) / (1 - g - t) * H = (g + t) * H / (1 - g - t) := by ring
    rw [heq]
    linarith
  · intro h
    have hh : (g + t) * H / (1 - g - t) ≤ L + e := by
      have heq : (g + t) / (1 - g - t) * H = (g + t) * H / (1 - g - t) := by ring
      rw [heq] at h
      linarith
    have hp := (div_le_iff₀ ha).mp hh
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (L + e) 0) ha.le]

/-- The logarithmic access deadline keeps the complete entering activity
and the two-sided original innovation allowance. -/
theorem held_deadline {ν T x α b t : ℝ} (hν : 0 < ν) (hx : x < α)
    (hb : 0 ≤ b) (hT : α + 2 * b < T)
    (ht : Real.log ((T - x) / (T - α - 2 * b)) / ν < t) :
    α < RedundantPrice.held ν t x T - 2 * b := by
  have hA : 0 < T - x := by linarith
  have hD : 0 < T - α - 2 * b := by linarith
  have hR : 0 < (T - x) / (T - α - 2 * b) := div_pos hA hD
  have hl := (div_lt_iff₀ hν).mp ht
  have he := Real.exp_lt_exp.mpr
    (show -ν * t < -Real.log ((T - x) / (T - α - 2 * b)) by linarith)
  rw [Real.exp_neg, Real.exp_log hR, inv_div] at he
  have hm := (lt_div_iff₀ hA).mp he
  dsimp [RedundantPrice.held]
  nlinarith

end
end MindFormal.A640ImaginedGoal
