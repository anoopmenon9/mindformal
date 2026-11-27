/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A641Practice.DoseNoise
import MindFormal.Tools.ActivityConvolution
import Mathlib.Tactic

/-! Signed endpoint bounds for a moving, nonnegative loss rate. Kernels
appear only in ordinary pathwise integrals; original noise is charged once. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

def relaxationTime (A H : ℝ) : ℝ :=
  if A = 0 then H else (1 - Real.exp (-A * H)) / A

theorem relaxation_integral {A H : ℝ} (hA : 0 ≤ A) :
    (∫ s in (0 : ℝ)..H, Real.exp (-A * (H - s))) = relaxationTime A H := by
  by_cases ha : A = 0
  · simp [ha, relaxationTime]
  · rw [relaxationTime, ite_eq_right ha]
    exact (eq_div_iff ha).mpr (by
      simpa only [mul_comm] using expKernel_integral (lt_of_le_of_ne hA (Ne.symm ha)) H)

theorem dose_kernel_lower {A : ℝ → ℝ} {H Aplus s : ℝ}
    (hH : 0 ≤ H) (hA : IntervalIntegrable A volume 0 H)
    (hbound : ∀ u ∈ Icc (0 : ℝ) H, A u ≤ Aplus) (hs : s ∈ Icc (0 : ℝ) H) :
    Real.exp (-Aplus * (H - s)) ≤ doseKernel A H s := by
  have h0s : IntervalIntegrable A volume 0 s := hA.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2)
  have hsH : IntervalIntegrable A volume s H := hA.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le hs.2]
    exact Icc_subset_Icc hs.1 le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hsH
  have hle := intervalIntegral.integral_mono_on hs.2 hsH
    (intervalIntegrable_const (c := Aplus)) (fun u hu ↦ hbound u ⟨hs.1.trans hu.1, hu.2⟩)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  apply Real.exp_le_exp.mpr
  nlinarith

theorem gain_endpoint_lower {A F ξ : ℝ → ℝ} {H Aplus f₀ b Z : ℝ}
    (hH : 0 ≤ H) (hA : IntervalIntegrable A volume 0 H)
    (hF : IntervalIntegrable F volume 0 H) (hξ : Continuous ξ)
    (hAplus : 0 ≤ Aplus) (hf₀ : 0 ≤ f₀)
    (hbound : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ A s ∧ A s ≤ Aplus)
    (hforcing : ∀ s ∈ Icc (0 : ℝ) H, f₀ ≤ F s)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) H, |ξ s| ≤ b)
    (he : Z = (∫ s in (0 : ℝ)..H, doseKernel A H s * F s) +
      (ξ H - ∫ s in (0 : ℝ)..H, doseKernel A H s * A s * ξ s)) :
    f₀ * relaxationTime Aplus H - 2 * b ≤ Z := by
  have hn := A641Practice.dose_noise_bound hH hA hξ
    (fun s hs ↦ (hbound s hs).1) hnoise
  have hi : IntervalIntegrable (fun s ↦ doseKernel A H s * F s) volume 0 H :=
    hF.continuousOn_mul (doseKernel_continuousOn hA)
  have hj : IntervalIntegrable (fun s ↦ Real.exp (-Aplus * (H - s)) * f₀)
      volume 0 H := (by fun_prop : Continuous
        (fun s : ℝ ↦ Real.exp (-Aplus * (H - s)) * f₀)).intervalIntegrable _ _
  have hf := intervalIntegral.integral_mono_on hH hj hi (fun s hs ↦
    mul_le_mul (dose_kernel_lower hH hA (fun u hu ↦ (hbound u hu).2) hs)
      (hforcing s hs) hf₀ (doseKernel_pos _ _ _).le)
  rw [intervalIntegral.integral_mul_const, relaxation_integral hAplus] at hf
  linarith [(abs_le.mp hn).1]

theorem gain_endpoint_upper {A F ξ : ℝ → ℝ} {H Aplus f₀ b Z : ℝ}
    (hH : 0 ≤ H) (hA : IntervalIntegrable A volume 0 H)
    (hF : IntervalIntegrable F volume 0 H) (hξ : Continuous ξ)
    (hAplus : 0 ≤ Aplus) (hf₀ : 0 ≤ f₀)
    (hbound : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ A s ∧ A s ≤ Aplus)
    (hforcing : ∀ s ∈ Icc (0 : ℝ) H, F s ≤ -f₀)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) H, |ξ s| ≤ b)
    (he : Z = (∫ s in (0 : ℝ)..H, doseKernel A H s * F s) +
      (ξ H - ∫ s in (0 : ℝ)..H, doseKernel A H s * A s * ξ s)) :
    Z ≤ -f₀ * relaxationTime Aplus H + 2 * b := by
  have he' : -Z = (∫ s in (0 : ℝ)..H, doseKernel A H s * (-F s)) +
      (-ξ H - ∫ s in (0 : ℝ)..H, doseKernel A H s * A s * (-ξ s)) := by
    simp only [mul_neg, intervalIntegral.integral_neg]
    linarith [he]
  have hh := gain_endpoint_lower hH hA hF.neg hξ.neg hAplus hf₀ hbound
    (fun s hs ↦ by simpa only [Pi.neg_apply, le_neg] using hforcing s hs)
    (fun s hs ↦ by simpa only [Pi.neg_apply, abs_neg] using hnoise s hs) he'
  linarith

end
end MindFormal.CompanionAttention
