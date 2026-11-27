/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution

/-! The midpoint estimate for a zero-area target pulse. The cancellation is
at the level of actual normalized targets, rather than raw sensed inputs. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory

/-- Subtracting the midpoint of a bounded weight uses precisely the
zero-area premise and gives half the weight range times the L1 norm. -/
theorem zero_area_weight_bound {a b m M : ℝ} (hab : a ≤ b)
    (f w : ℝ → ℝ) (hf : IntervalIntegrable f volume a b)
    (hw : ContinuousOn w (Icc a b)) (hzero : (∫ s in a..b, f s) = 0)
    (hbound : ∀ s ∈ Icc a b, m ≤ w s ∧ w s ≤ M) :
    |∫ s in a..b, w s * f s| ≤ (M - m) / 2 * ∫ s in a..b, |f s| := by
  let c := (M + m) / 2
  have hi : IntervalIntegrable (fun s ↦ w s * f s) volume a b :=
    hf.continuousOn_mul (by simpa only [uIcc_of_le hab] using hw)
  have hj : IntervalIntegrable (fun s ↦ (w s - c) * f s) volume a b :=
    hf.continuousOn_mul (by
      rw [uIcc_of_le hab]
      exact hw.sub (continuousOn_const (c := c)))
  have he : (∫ s in a..b, w s * f s) = ∫ s in a..b, (w s - c) * f s := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi (hf.const_mul c),
      intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]
  rw [he]
  calc
    _ ≤ ∫ s in a..b, |(w s - c) * f s| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, (M - m) / 2 * |f s| := by
      apply intervalIntegral.integral_mono_on hab hj.abs (hf.abs.const_mul _)
      intro s hs
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply abs_le.mpr
      have h := hbound s hs
      dsimp [c]
      constructor <;> linarith [h.1, h.2]
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- The exact printed exponential coefficient, including the decay from
the end of the pulse to the observation time. -/
theorem zero_area_pulse {ν a h t : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a (a + h))
    (hz : (∫ s in a..(a + h), f s) = 0) :
    |ν * ∫ s in a..(a + h), Real.exp (-ν * (t - s)) * f s| ≤
      ν / 2 * Real.exp (-ν * (t - a - h)) * (1 - Real.exp (-ν * h)) *
        ∫ s in a..(a + h), |f s| := by
  have he := zero_area_weight_bound
    (m := Real.exp (-ν * (t - a))) (M := Real.exp (-ν * (t - a - h)))
    (show a ≤ a + h by linarith) f
    (fun s ↦ Real.exp (-ν * (t - s))) hf (by fun_prop) hz (by
      intro s hs
      constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith [hs.1, hs.2])
  have hsplit : Real.exp (-ν * (t - a)) =
      Real.exp (-ν * (t - a - h)) * Real.exp (-ν * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_mul, abs_of_pos hν]
  have hb := mul_le_mul_of_nonneg_left he hν.le
  convert hb using 1
  rw [hsplit]
  ring

/-- Restricting an integrable pulse supported in [a,a+h] loses no part of
its convolution on the full observation interval. -/
theorem pulse_restrict {a h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a + h ≤ t)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (hsupp : ∀ s ∈ Icc (0 : ℝ) t, s ∉ Icc a (a + h) → f s = 0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc (0 : ℝ) t)) :
    (∫ s in (0 : ℝ)..t, w s * f s) = ∫ s in a..(a + h), w s * f s := by
  have h0t : 0 ≤ t := ha.trans ((by linarith : a ≤ a + h).trans ht)
  have hi := hf.continuousOn_mul (by simpa only [uIcc_of_le h0t] using hw)
  have h0a : IntervalIntegrable (fun s ↦ w s * f s) volume 0 a := hi.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le h0t]
    exact Icc_subset_Icc le_rfl (by linarith))
  have hah : IntervalIntegrable (fun s ↦ w s * f s) volume a (a + h) := hi.mono_set (by
    rw [uIcc_of_le (by linarith : a ≤ a + h), uIcc_of_le h0t]
    exact Icc_subset_Icc ha ht)
  have hht : IntervalIntegrable (fun s ↦ w s * f s) volume (a + h) t := hi.mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le h0t]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hleft : (∫ s in (0 : ℝ)..a, w s * f s) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne a)] with s hs hne
    change w s * f s = 0
    rw [hsupp s ⟨hs.1.le, hs.2.trans (by linarith)⟩ (by
      intro h
      exact hne (le_antisymm hs.2 h.1)), mul_zero]
  have hright : (∫ s in (a + h)..t, w s * f s) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change w s * f s = 0
    rw [hsupp s ⟨by linarith [hs.1], hs.2⟩ (by
      intro h
      exact (not_lt_of_ge h.2) hs.1), mul_zero]
  have he := intervalIntegral.integral_add_adjacent_intervals h0a hah
  have he' := intervalIntegral.integral_add_adjacent_intervals (h0a.trans hah) hht
  linarith

end
end MindFormal.CompanionBounds
