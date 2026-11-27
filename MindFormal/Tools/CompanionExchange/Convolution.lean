import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory

theorem expConv_constant {ν : ℝ} (hν : 0 < ν) (c t : ℝ) :
    expConv ν c (fun _ ↦ c) t = c := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  rw [← mul_assoc, expKernel_integral hν t]
  ring

/-- Neither a stable leak nor its trace filter enlarges a uniform target
error when the reference starts at the same constant. -/
theorem expConv_constant_error {ν c d t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (bound : ∀ s ∈ Icc 0 t, |f s - c| ≤ d) :
    |expConv ν c f t - c| ≤ d := by
  have h := expConv_sub_le (x₀ := c) (xb₀ := c) hν ht hf
    (intervalIntegrable_const (c := c))
    (d₀ := 0) (by simp)
  rw [expConv_constant hν] at h
  have hi : IntervalIntegrable (fun s ↦ |f s - c|) volume 0 t := by
    simpa only [Real.norm_eq_abs] using (hf.sub (intervalIntegrable_const (c := c))).norm
  have hb := (expConv_bounds hν ht (by norm_num : (0 : ℝ) ≤ 0)
    hi (fun s _ ↦ abs_nonneg (f s - c)) bound).2
  rw [max_eq_right hd, expConv_eq] at hb
  simp only [mul_zero, zero_add] at hb
  simp only [zero_add] at h
  exact h.trans hb

end
end MindFormal.CompanionExchange
