import MindFormal.Equations.A881CalibratedScan.HeldCrossing
import MindFormal.Tools.A881CalibratedScan.DistractorPrice

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

theorem fixed_support_flat_iff {σ z d g ν x b n₁ n₂ : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (hd : 0 ≤ d) (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b) (ha₂ : b < scanTarget σ z d g n₂) :
    referenceLatency ν (scanTarget σ z d g n₁) x b =
      referenceLatency ν (scanTarget σ z d g n₂) x b ↔ d = 0 := by
  constructor
  · intro he
    by_contra hd0
    exact (ne_of_lt (scan_latency_slowdown hσ hz (lt_of_le_of_ne hd (Ne.symm hd0))
      hn₁ hn hν hx hb ha₂)) he
  · rintro rfl
    simp [scanTarget, scanPool]

theorem constant_share_calibration {σ z d n c : ℝ} (hc : c < 1)
    (hp : 0 < scanPool σ z d n) :
    z / scanPool σ z d n = c ↔ z = c * (σ + (n - 1) * d) / (1 - c) := by
  rw [div_eq_iff hp.ne', eq_div_iff (by linarith : (1 : ℝ) - c ≠ 0)]
  dsimp [scanPool]
  constructor <;> intro h <;> nlinarith

theorem distractor_finite_hit_iff {σ z d g ν x b n : ℝ}
    (hσ : 0 < σ) (hz : 0 ≤ z) (hd : 0 < d) (hn : 1 ≤ n)
    (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b) (hgb : 0 < g + b) :
    (∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν (scanTarget σ z d g n) x t) ↔
      n - 1 < (z / (g + b) - σ - z) / d := by
  rw [held_finite_hit_iff hν hx, scan_target_threshold hσ hz hd hn hb hgb]

theorem equality_no_finite_hit {ν x b : ℝ} (hν : 0 < ν) (hx : x < b) :
    (∀ t : ℝ, 0 ≤ t → referenceActivity ν b x t < b) ∧
      Filter.Tendsto (referenceActivity ν b x) Filter.atTop (nhds b) := by
  refine ⟨fun _ ht ↦ reference_below_limit hν hx le_rfl ht, ?_⟩
  have he : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-ν * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hν)).2 Filter.tendsto_id)
  have hh := Filter.Tendsto.add_const b (he.const_mul (x - b))
  change Filter.Tendsto (fun t : ℝ ↦ b + (x - b) * Real.exp (-ν * t)) Filter.atTop (nhds b)
  simpa only [mul_zero, zero_add, add_zero, add_comm] using hh

theorem distractor_slope_positive {σ z d g ν x b n : ℝ}
    (hz : 0 < z) (hd : 0 < d) (hν : 0 < ν) (hp : 0 < scanPool σ z d n)
    (hx : x < b) (ha : b < z / scanPool σ z d n - g) :
    0 < (b - x) * z * d / (ν * (scanPool σ z d n) ^ 2 *
      (z / scanPool σ z d n - g - x) * (z / scanPool σ z d n - g - b)) := by
  apply div_pos
  · positivity
  · exact mul_pos (mul_pos (mul_pos hν (sq_pos_of_pos hp)) (by linarith)) (by linarith)

end
end MindFormal.A881CalibratedScan
