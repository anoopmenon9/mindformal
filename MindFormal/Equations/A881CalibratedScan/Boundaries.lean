import MindFormal.Equations.A881CalibratedScan.Calibration
import MindFormal.Tools.A881CalibratedScan.SlopeBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

theorem threshold_equality {σ z d g b n : ℝ} (hσ : 0 < σ)
    (hz : 0 ≤ z) (hd : 0 < d) (hn : 1 ≤ n) (hb : 0 ≤ b) (hgb : 0 < g + b)
    (he : n - 1 = (z / (g + b) - σ - z) / d) : scanTarget σ z d g n = b := by
  have hp := scan_pool_pos hσ hz hd.le hn
  have hh := (eq_div_iff hd.ne').mp he
  have hP : scanPool σ z d n = z / (g + b) := by dsimp [scanPool]; linarith
  have hz' : 0 < z := by
    by_contra! hz0
    have hh0 := div_nonpos_of_nonpos_of_nonneg hz0 hgb.le
    rw [← hP] at hh0
    linarith
  have hshare : z / scanPool σ z d n = g + b := by
    rw [hP]
    field_simp
  rw [scanTarget, hshare]
  simp only [add_sub_cancel_left, max_eq_left hb]

theorem at_threshold_only_approaches {σ z d g ν x b n : ℝ}
    (hσ : 0 < σ) (hz : 0 ≤ z) (hd : 0 < d) (hn : 1 ≤ n)
    (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b) (hgb : 0 < g + b)
    (he : n - 1 = (z / (g + b) - σ - z) / d) :
    (∀ t : ℝ, 0 ≤ t → referenceActivity ν (scanTarget σ z d g n) x t < b) ∧
      Filter.Tendsto (referenceActivity ν (scanTarget σ z d g n) x) Filter.atTop (nhds b) := by
  rw [threshold_equality hσ hz hd hn hb hgb he]
  exact equality_no_finite_hit hν hx

theorem beyond_threshold_no_hit {σ z d g ν x b n : ℝ}
    (hσ : 0 < σ) (hz : 0 ≤ z) (hd : 0 < d) (hn : 1 ≤ n)
    (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b) (hgb : 0 < g + b)
    (he : (z / (g + b) - σ - z) / d ≤ n - 1) :
    ¬ ∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν (scanTarget σ z d g n) x t := by
  rw [distractor_finite_hit_iff hσ hz hd hn hν hx hb hgb]
  exact not_lt.mpr he

/-- With fixed support and extra positive load, exact flatness cannot
persist at two distinct reachable sizes. Clipped-to-zero branches are excluded
by their required strict read clearance. -/
theorem reachable_derivative_positive {σ z d g ν x b n : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (hd : 0 < d) (hn : 1 ≤ n)
    (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b) (ha : b < scanTarget σ z d g n) :
    HasDerivAt (fun m ↦ referenceLatency ν (scanTarget σ z d g m) x b)
      (scanSlope σ z d g ν x b n) n ∧ 0 < scanSlope σ z d g ν x b n := by
  have hraw : b < z / scanPool σ z d n - g := by
    rw [scanTarget, lt_max_iff] at ha
    exact ha.resolve_right (not_lt.mpr hb)
  have hp := scan_pool_pos hσ hz.le hd.le hn
  exact ⟨clipped_latency_derivative hν hp hx hb hraw,
    distractor_slope_positive hz hd hν hp hx hraw⟩

end
end MindFormal.A881CalibratedScan
