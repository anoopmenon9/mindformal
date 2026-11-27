/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionBounds.ReflectedConvolution

/-! Constant lower target and the original-innovation tube. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

theorem discountedVariation_abs {ν H b : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 H))
    (hb : ∀ s ∈ Icc 0 H, |w s| ≤ b) :
    |CompanionBounds.discountedVariation ν w H| ≤ 2 * b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, hH⟩)
  have hi : IntervalIntegrable w volume 0 H := hw.intervalIntegrable_of_Icc hH
  have hmono := intervalIntegral.integral_mono_on hH
    (hi.abs.continuousOn_mul (by fun_prop))
    ((by fun_prop : Continuous
      (fun s : ℝ ↦ Real.exp (-ν * (H - s)) * b)).intervalIntegrable _ _)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le)
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun s : ℝ ↦ Real.exp (-ν * (H - s)) * w s) hH
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at habs
  have hbound := mul_le_mul_of_nonneg_left (habs.trans hmono) hν.le
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, expKernel_integral hν] at hbound
  have htri := abs_sub (w H)
    (ν * ∫ s in (0 : ℝ)..H, Real.exp (-ν * (H - s)) * w s)
  rw [abs_mul, abs_of_pos hν] at htri
  dsimp [CompanionBounds.discountedVariation]
  have he : 0 ≤ Real.exp (-ν * H) * b := mul_nonneg (Real.exp_pos _).le hb0
  nlinarith [hb H ⟨hH, le_rfl⟩]

theorem expConv_constant_lower {ν H x₀ L : ℝ} {T : ℝ → ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (hT : IntervalIntegrable T volume 0 H)
    (hL : ∀ s ∈ Icc 0 H, L ≤ T s) :
    Real.exp (-ν * H) * x₀ + L * (1 - Real.exp (-ν * H)) ≤
      expConv ν x₀ T H := by
  have hm := expConv_mono hν hH (x₀ := x₀) (x₀' := x₀) le_rfl
    (intervalIntegrable_const (c := L)) hT hL
  rw [expConv_eq, intervalIntegral.integral_mul_const, ← mul_assoc,
    expKernel_integral hν] at hm
  simpa only [mul_comm L] using hm

end
end MindFormal.CompanionAttention
