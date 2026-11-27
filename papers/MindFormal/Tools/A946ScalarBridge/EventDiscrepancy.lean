/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory

/-- Binary focus disagreement is charged on its entire occupied time
set. Both the target-range price and the L1 occupation price are valid;
no future event agreement is a premise of either bound. -/
theorem event_discrepancy_bound {ν t ell : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (d : ℝ → ℝ) (hi : IntervalIntegrable d volume 0 t)
    (hd : ∀ s ∈ Icc 0 t, 0 ≤ d s ∧ d s ≤ 1)
    (occupation : (∫ s in (0 : ℝ)..t, d s) ≤ ell) :
    ν * (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * d s) ≤
      min (1 - Real.exp (-ν * t)) (ν * ell) := by
  have he : Continuous (fun s : ℝ ↦ Real.exp (-ν * (t - s))) := by fun_prop
  have hid := hi.continuousOn_mul he.continuousOn
  refine le_min ?_ ?_
  · rw [← expKernel_integral hν t]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on ht hid (he.intervalIntegrable _ _)
    intro s hs
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hd s hs).2
  · apply (mul_le_mul_of_nonneg_left ?_ hν.le).trans
      (mul_le_mul_of_nonneg_left occupation hν.le)
    apply intervalIntegral.integral_mono_on ht hid hi
    intro s hs
    have hek : Real.exp (-ν * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    exact mul_le_of_le_one_left (hd s hs).1 hek

theorem event_discrepancy_zero {ν t : ℝ} (d : ℝ → ℝ)
    (agreement : ∀ᵐ s ∂volume.restrict (uIoc 0 t), d s = 0) :
    ν * (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * d s) = 0 := by
  have he : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * d s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [ae_restrict_iff' measurableSet_uIoc] at agreement
        filter_upwards [agreement] with s hs hsmem
        simp only [hs hsmem, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [he, mul_zero]

end
end MindFormal.A946ScalarBridge
