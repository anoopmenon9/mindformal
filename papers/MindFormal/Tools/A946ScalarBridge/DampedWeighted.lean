/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.A946ScalarBridge.Damped

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory

/-- The complete target estimate with the feedback kernel retained. -/
theorem expConv_weighted_retained {ν t H Ca Cb C0 Cφ Δa Δb : ℝ} {f a b φ : ℝ → ℝ} (hν : 0 < ν)
    (ht : 0 ≤ t) (htH : t ≤ H) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hC0 : 0 ≤ C0) (_hCφ : 0 ≤ Cφ)
    (hfi : IntervalIntegrable f volume 0 t) (hai : IntervalIntegrable a volume 0 t)
    (hbi : IntervalIntegrable b volume 0 t) (hφi : IntervalIntegrable φ volume 0 t)
    (_hφ0 : ∀ w ∈ Icc 0 t, 0 ≤ φ w)
    (hf : ∀ w ∈ Icc 0 t, |f w| ≤ Ca * a w + Cb * b w + C0 + Cφ * φ w)
    (hΔa : ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * a w ≤ Δa)
    (hΔb : ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * b w ≤ Δb) :
    ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * |f w| ≤
      Ca * Δa + Cb * Δb + C0 * (1 - Real.exp (-ν * H)) + ν * Cφ * ∫ w in (0 : ℝ)..t,
        Real.exp (-ν * (t - w)) * φ w := by
  have he_c : Continuous fun w ↦ Real.exp (-ν * (t - w)) := by fun_prop
  have hea : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * a w) volume 0 t :=
    hai.continuousOn_mul he_c.continuousOn
  have heb : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * b w) volume 0 t :=
    hbi.continuousOn_mul he_c.continuousOn
  have heφ : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * φ w) volume 0 t :=
    hφi.continuousOn_mul he_c.continuousOn
  have he1 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w))) volume 0 t :=
    he_c.intervalIntegrable _ _
  have hef : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * |f w|) volume 0 t :=
    hfi.abs.continuousOn_mul he_c.continuousOn
  set Ia := ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * a w
  set Ib := ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * b w
  set Ie := ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w))
  set Iφ := ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * φ w
  have hsum : IntervalIntegrable (fun w ↦ Ca * (Real.exp (-ν * (t - w)) * a w) +
      Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
      Cφ * (Real.exp (-ν * (t - w)) * φ w)) volume 0 t :=
    (((hea.const_mul Ca).add (heb.const_mul Cb)).add (he1.const_mul C0)).add (heφ.const_mul Cφ)
  have hmono : ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * |f w| ≤
      ∫ w in (0 : ℝ)..t, (Ca * (Real.exp (-ν * (t - w)) * a w) +
        Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
        Cφ * (Real.exp (-ν * (t - w)) * φ w)) := by
    apply intervalIntegral.integral_mono_on ht hef hsum
    intro w hw
    have := mul_le_mul_of_nonneg_left (hf w hw) (Real.exp_pos (-ν * (t - w))).le
    linarith
  have hsplit : ∫ w in (0 : ℝ)..t, (Ca * (Real.exp (-ν * (t - w)) * a w) +
        Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
        Cφ * (Real.exp (-ν * (t - w)) * φ w)) = Ca * Ia + Cb * Ib + C0 * Ie + Cφ * Iφ := by
    rw [intervalIntegral.integral_add (((hea.const_mul Ca).add (heb.const_mul Cb)).add
        (he1.const_mul C0)) (heφ.const_mul Cφ),
      intervalIntegral.integral_add ((hea.const_mul Ca).add (heb.const_mul Cb)) (he1.const_mul C0),
      intervalIntegral.integral_add (hea.const_mul Ca) (heb.const_mul Cb),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hIe : ν * Ie ≤ 1 - Real.exp (-ν * H) := by
    rw [expKernel_integral hν t]
    have : Real.exp (-ν * H) ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hmono.trans (le_of_eq hsplit)) hν.le
  have h2 : ν * (Ca * Ia) ≤ Ca * Δa := by nlinarith [mul_le_mul_of_nonneg_left hΔa hCa]
  have h3 : ν * (Cb * Ib) ≤ Cb * Δb := by nlinarith [mul_le_mul_of_nonneg_left hΔb hCb]
  have h4 : ν * (C0 * Ie) ≤ C0 * (1 - Real.exp (-ν * H)) := by
    nlinarith [mul_le_mul_of_nonneg_left hIe hC0]
  nlinarith

theorem damped_kernel_bound {H A ν L : ℝ} (hν : 0 < ν) (hL : 0 ≤ L)
    (D : ℝ → ℝ) (hD : Continuous D)
    (ineq : ∀ t ∈ Icc 0 H, D t ≤ A + ν * L *
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * D s) :
    ∀ t ∈ Icc 0 H, D t ≤ A * dampedAmplification ν L t := by
  apply damped_convolution_bound hν hL D hD
  intro t ht
  have he : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * D s) =
      Real.exp (-ν * t) * ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * D s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simpa only [he, mul_assoc] using ineq t ht

end
end MindFormal.A946ScalarBridge
