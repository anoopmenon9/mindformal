/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.WritingVariation

/-! The constant-coefficient comparison of 04.30 (S5). The zero innovation
here belongs only to the printed comparison calculation. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

/-- Solve the printed complete scalar relation comparison, allowing an
integrable time-varying gain. Both relation terms have already been
collected in the constants a and b; a is nonzero. No native hold or
noise-free admitted experiment is asserted. -/
theorem constant_gain_solution {H a b w₀ : ℝ} (hH : 0 ≤ H) (ha : a ≠ 0)
    (m w : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H) (hw : Continuous w)
    (he : ∀ t ∈ Icc 0 H, w t = w₀ + ∫ s in (0 : ℝ)..t, m s * (b - a * w s)) :
    w H = b / a + (w₀ - b / a) * Real.exp (-a * ∫ s in (0 : ℝ)..H, m s) := by
  have h := linear_variation (W0 := w₀ - b / a) hH
    (fun t ↦ w t - b / a) (fun _ ↦ 0) (fun t ↦ a * m t) (fun _ ↦ 0)
    (hm.const_mul a) intervalIntegrable_const (hw.sub continuous_const) continuous_const
    (by
      intro t ht
      rw [he t ht]
      have hf : (fun s ↦ (0 : ℝ) - a * m s * (w s - b / a)) =
          fun s ↦ m s * (b - a * w s) := by
        funext s
        field_simp
        ring
      rw [hf]
      ring)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero,
    intervalIntegral.integral_const_mul] at h
  rw [← neg_mul] at h
  linarith

theorem constant_gain_difference {a target w₀ ΛH ΛL : ℝ} (ha : 0 < a)
    (hΛ : ΛL < ΛH) :
    let wH := target + (w₀ - target) * Real.exp (-a * ΛH)
    let wL := target + (w₀ - target) * Real.exp (-a * ΛL)
    wH - wL = (target - w₀) * (Real.exp (-a * ΛL) - Real.exp (-a * ΛH)) ∧
      (wL < wH ↔ w₀ < target) ∧ (wH = wL ↔ w₀ = target) ∧
      (wH < wL ↔ target < w₀) := by
  dsimp only
  have he : 0 < Real.exp (-a * ΛL) - Real.exp (-a * ΛH) := by
    apply sub_pos.mpr
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hid : (target + (w₀ - target) * Real.exp (-a * ΛH)) -
      (target + (w₀ - target) * Real.exp (-a * ΛL)) =
        (target - w₀) * (Real.exp (-a * ΛL) - Real.exp (-a * ΛH)) := by ring
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [← sub_pos, hid, mul_pos_iff_of_pos_right he, sub_pos]
  · rw [← sub_eq_zero, hid, mul_eq_zero]
    simp only [ne_of_gt he, or_false, sub_eq_zero]
    exact eq_comm
  · rw [← sub_neg, hid]
    constructor
    · intro hh
      have : target - w₀ < 0 := lt_of_not_ge fun hn ↦
        (not_le_of_gt hh) (mul_nonneg hn he.le)
      linarith
    · intro hh
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hh) he

end
end MindFormal.CompanionAttention
