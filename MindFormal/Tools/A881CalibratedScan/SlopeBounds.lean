import MindFormal.Tools.A881CalibratedScan.DistractorPrice

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention Filter
open scoped Topology

def scanSlope (σ z d g ν x b n : ℝ) : ℝ :=
  (b - x) * z * d / (ν * (scanPool σ z d n) ^ 2 *
    (z / scanPool σ z d n - g - x) * (z / scanPool σ z d n - g - b))

/-- The derivative belongs to the clipped complete target on its reachable
branch, rather than to an unrelated unclipped response. -/
theorem clipped_latency_derivative {σ z d g ν x b n : ℝ}
    (hν : 0 < ν) (hp : 0 < scanPool σ z d n)
    (hx : x < b) (hb : 0 ≤ b) (ha : b < z / scanPool σ z d n - g) :
    HasDerivAt (fun m ↦ referenceLatency ν (scanTarget σ z d g m) x b)
      (scanSlope σ z d g ν x b n) n := by
  have hc : ContinuousAt (fun m ↦ z / scanPool σ z d m - g) n := by
    unfold scanPool
    fun_prop (disch := positivity)
  have hpos := hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < z / scanPool σ z d n - g by linarith))
  apply (scan_latency_derivative hν hp hx ha).congr_of_eventuallyEq
  filter_upwards [hpos] with m hm
  simp only [scanTarget, max_eq_left hm.le]

/-- A finite clearance gives an explicit finite small-slope budget. -/
theorem scan_slope_bound {σ z d g ν x b n ε : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (hd : 0 < d) (hn : 1 ≤ n)
    (hν : 0 < ν) (hx : x < b) (hε : 0 < ε)
    (ha : ε ≤ z / scanPool σ z d n - g - b) :
    scanSlope σ z d g ν x b n ≤ z * d / (ν * σ ^ 2 * ε) := by
  have hp := scan_pool_pos hσ hz.le hd.le hn
  have hpσ : σ ≤ scanPool σ z d n := by
    dsimp [scanPool]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd.le]
  have hax : 0 < z / scanPool σ z d n - g - x := by linarith
  have hab : 0 < z / scanPool σ z d n - g - b := by linarith
  unfold scanSlope
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : σ ^ 2 ≤ (scanPool σ z d n) ^ 2 := by nlinarith
  have hc : (b - x) * (ν * σ ^ 2 * ε) ≤
      ν * (scanPool σ z d n) ^ 2 *
        (z / scanPool σ z d n - g - x) * (z / scanPool σ z d n - g - b) := by
    calc
      _ ≤ ν * (scanPool σ z d n) ^ 2 * (b - x) * ε := by
        nlinarith [mul_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hsq))
          (mul_nonneg (by linarith : 0 ≤ b - x) hε.le)]
      _ ≤ _ := by gcongr; linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hz.le hd.le)]

def clearanceSize (σ z d g b ε : ℝ) : ℝ :=
  1 + (z / (g + b + ε) - σ - z) / d

theorem clearance_pool {σ z d g b ε : ℝ} (hd : d ≠ 0) :
    scanPool σ z d (clearanceSize σ z d g b ε) = z / (g + b + ε) := by
  dsimp [scanPool, clearanceSize]
  field_simp
  ring

theorem clearance_target {σ z d g b ε : ℝ} (hz : 0 < z) (hd : 0 < d)
    (_hgb : 0 < g + b + ε) :
    z / scanPool σ z d (clearanceSize σ z d g b ε) - g = b + ε := by
  rw [clearance_pool hd.ne']
  field_simp
  ring

/-- At the finite boundary the R18 slope diverges along positive
clearances. This concerns the fixed-calibration comparison, not a noise-free
claim about arbitrarily many native reads. -/
theorem scan_slope_at_boundary {σ z d g ν x b : ℝ}
    (hz : 0 < z) (hd : 0 < d) (hν : 0 < ν) (hx : x < b) (hgb : 0 < g + b) :
    Tendsto (fun ε ↦ scanSlope σ z d g ν x b (clearanceSize σ z d g b ε))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let f : ℝ → ℝ := fun ε ↦ (b - x) * d * (g + b + ε) ^ 2 /
    (ν * z * (b + ε - x))
  have hbx : 0 < b - x := sub_pos.mpr hx
  have hden : ν * z * (b + 0 - x) ≠ 0 := by
    simpa only [add_zero] using (mul_pos (mul_pos hν hz) hbx).ne'
  have hc : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := assumption)
  have hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hf0 : 0 < f 0 := by
    dsimp [f]
    simp only [add_zero]
    exact div_pos (mul_pos (mul_pos hbx hd) (sq_pos_of_pos hgb))
      (mul_pos (mul_pos hν hz) hbx)
  have ht := hf.pos_mul_atTop hf0 tendsto_inv_nhdsGT_zero
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hgb' : 0 < g + b + ε := by linarith
  have hbe : b + ε - x ≠ 0 := by linarith
  rw [scanSlope, clearance_target hz hd hgb', clearance_pool hd.ne']
  dsimp [f]
  field_simp [hbe, hε'.ne', hν.ne', hz.ne', hgb'.ne']
  ring

end
end MindFormal.A881CalibratedScan
