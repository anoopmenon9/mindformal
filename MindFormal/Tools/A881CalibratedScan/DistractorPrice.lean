import MindFormal.Tools.A881CalibratedScan.HeldFlatness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

def scanPool (σ z d n : ℝ) : ℝ := σ + z + (n - 1) * d
def scanTarget (σ z d g n : ℝ) : ℝ := max (z / scanPool σ z d n - g) 0

theorem scan_pool_pos {σ z d n : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (hn : 1 ≤ n) : 0 < scanPool σ z d n := by
  dsimp [scanPool]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd]

theorem scan_target_threshold {σ z d g b n : ℝ} (hσ : 0 < σ)
    (hz : 0 ≤ z) (hd : 0 < d) (hn : 1 ≤ n) (hb : 0 ≤ b) (hgb : 0 < g + b) :
    b < scanTarget σ z d g n ↔
      n - 1 < (z / (g + b) - σ - z) / d := by
  have hp := scan_pool_pos hσ hz hd.le hn
  rw [scanTarget, lt_max_iff]
  have hb0 : ¬ b < (0 : ℝ) := not_lt.mpr hb
  simp only [hb0, or_false]
  rw [lt_div_iff₀ hd]
  constructor
  · intro h
    have hh : (g + b) * scanPool σ z d n < z :=
      (lt_div_iff₀ hp).mp (by linarith : g + b < z / scanPool σ z d n)
    have hh' := (lt_div_iff₀ hgb).mpr (show scanPool σ z d n * (g + b) < z by nlinarith)
    dsimp [scanPool] at hh'
    linarith
  · intro h
    have hh : scanPool σ z d n < z / (g + b) := by dsimp [scanPool]; linarith
    have hh' := (lt_div_iff₀ hgb).mp hh
    have hh'' := (lt_div_iff₀ hp).mpr (show (g + b) * scanPool σ z d n < z by nlinarith)
    linarith

theorem scan_target_strict {σ z d g n₁ n₂ : ℝ} (hσ : 0 < σ)
    (hz : 0 < z) (hd : 0 < d) (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    (ha₂ : 0 < z / scanPool σ z d n₂ - g) :
    scanTarget σ z d g n₂ < scanTarget σ z d g n₁ := by
  have hp₁ := scan_pool_pos hσ hz.le hd.le hn₁
  have hp₂ := scan_pool_pos hσ hz.le hd.le (hn₁.trans hn.le)
  have hp : scanPool σ z d n₁ < scanPool σ z d n₂ := by
    dsimp [scanPool]
    nlinarith [mul_pos (sub_pos.mpr hn) hd]
  have hs : z / scanPool σ z d n₂ < z / scanPool σ z d n₁ :=
    (div_lt_div_iff₀ hp₂ hp₁).mpr (by nlinarith [mul_pos hz (sub_pos.mpr hp)])
  rw [scanTarget, scanTarget, max_eq_left ha₂.le, max_eq_left (by linarith)]
  linarith

/-- R18 on the positive reachable branch, with the target's self-load in P. -/
theorem scan_latency_derivative {σ z d g ν x b n : ℝ}
    (hν : 0 < ν) (hp : 0 < scanPool σ z d n)
    (hx : x < b) (ha : b < z / scanPool σ z d n - g) :
    HasDerivAt (fun m ↦ referenceLatency ν (z / scanPool σ z d m - g) x b)
      ((b - x) * z * d / (ν * (scanPool σ z d n) ^ 2 *
        (z / scanPool σ z d n - g - x) * (z / scanPool σ z d n - g - b))) n := by
  have hP : HasDerivAt (scanPool σ z d) d n := by
    change HasDerivAt (fun m ↦ σ + z + (m - 1) * d) d n
    convert (((hasDerivAt_id n).sub_const 1).mul_const d).const_add (σ + z) using 1 <;>
      simp
  have hA := ((hasDerivAt_const n z).div hP hp.ne').sub_const g
  have hax : z / scanPool σ z d n - g - x ≠ 0 := by linarith
  have hab : z / scanPool σ z d n - g - b ≠ 0 := by linarith
  have hratio := ((hA.sub_const x).div (hA.sub_const b) hab).log (div_ne_zero hax hab)
  convert hratio.div_const ν using 1
  · rfl
  · dsimp
    field_simp
    ring

theorem scan_latency_slowdown {σ z d g ν x b n₁ n₂ : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (hd : 0 < d) (hn₁ : 1 ≤ n₁)
    (hn : n₁ < n₂) (hν : 0 < ν) (hx : x < b) (hb : 0 ≤ b)
    (ha₂ : b < scanTarget σ z d g n₂) :
    referenceLatency ν (scanTarget σ z d g n₁) x b <
      referenceLatency ν (scanTarget σ z d g n₂) x b := by
  have hraw : 0 < z / scanPool σ z d n₂ - g := by
    have hh := ha₂
    rw [scanTarget, lt_max_iff] at hh
    rcases hh with hh | hh
    · linarith
    · linarith
  exact referenceLatency_strict hν
    (scan_target_strict hσ hz hd hn₁ hn hraw) le_rfl hx ha₂

end
end MindFormal.A881CalibratedScan
