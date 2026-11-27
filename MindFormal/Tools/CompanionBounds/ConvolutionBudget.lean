/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution

/-! Summing the target convolution spends the full pool budget once. -/

namespace MindFormal.CompanionBounds
noncomputable section
open MeasureTheory Set
open scoped BigOperators

theorem sum_expConv_le {C : Type*} [Fintype C] {ν H b : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H) (x₀ : C → ℝ) (T : C → ℝ → ℝ)
    (hi : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hb : ∀ s ∈ Icc (0 : ℝ) H, ∑ i, T i s ≤ b) :
    (∑ i, expConv ν (x₀ i) (T i) H) ≤
      Real.exp (-ν * H) * (∑ i, x₀ i) + b * (1 - Real.exp (-ν * H)) := by
  have hw (i : C) : IntervalIntegrable (fun s ↦ Real.exp (-ν * (H - s)) * T i s)
      volume 0 H := (hi i).continuousOn_mul (by fun_prop)
  have he : (∑ i, expConv ν (x₀ i) (T i) H) =
      Real.exp (-ν * H) * (∑ i, x₀ i) +
        ν * ∫ s in (0 : ℝ)..H, Real.exp (-ν * (H - s)) * (∑ i, T i s) := by
    simp_rw [expConv_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hw i)]
    simp only [Finset.mul_sum]
  rw [he]
  refine add_le_add le_rfl ?_
  have hbound := intervalIntegral.integral_mono_on hH
    (by
      have hh := IntervalIntegrable.sum Finset.univ (fun i _ ↦ hw i)
      convert hh using 1
      ext s
      simp only [Finset.sum_apply, Finset.mul_sum])
    (show IntervalIntegrable (fun s ↦ Real.exp (-ν * (H - s)) * b) volume 0 H from
      (by fun_prop : Continuous
        (fun s : ℝ ↦ Real.exp (-ν * (H - s)) * b)).intervalIntegrable _ _)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le)
  have h := mul_le_mul_of_nonneg_left hbound hν.le
  rw [intervalIntegral.integral_mul_const] at h
  rw [← mul_assoc, expKernel_integral hν H] at h
  simpa only [mul_comm] using h

end
end MindFormal.CompanionBounds
