import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! The sharp uniform bound for the exact exponential filters. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory

theorem convolution_uniform {rate t d : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t)
    (he : ∀ᵐ r ∂volume, r ∈ Icc 0 t → |f r - g r| ≤ d) :
    |expConv rate 0 f t-expConv rate 0 g t| ≤ (1-Real.exp (-rate*t))*d := by
  have hc := expConv_sub_le (x₀ := 0) (xb₀ := 0) hrate ht hf hg (d₀ := 0) (by simp)
  have hi : (∫ r in (0:ℝ)..t, Real.exp (-rate*(t-r))*|f r-g r|) ≤
      ∫ r in (0:ℝ)..t, Real.exp (-rate*(t-r))*d := by
    apply intervalIntegral.integral_mono_ae_restrict ht
      ((hf.sub hg).abs.continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous fun r ↦ Real.exp (-rate*(t-r))*d).intervalIntegrable _ _)
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Icc] with r hr hrs
    exact mul_le_mul_of_nonneg_left (hr hrs) (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left hi hrate.le
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, expKernel_integral hrate t] at hh
  exact hc.trans (by simpa only [zero_add] using hh)

theorem convolution_uniform_le {rate t d : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t)
    (hd : 0 ≤ d) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t)
    (he : ∀ᵐ r ∂volume, r ∈ Icc 0 t → |f r - g r| ≤ d) :
    |expConv rate 0 f t-expConv rate 0 g t| ≤ d := by
  have hh := convolution_uniform hrate ht hf hg he
  nlinarith [mul_nonneg hd (Real.exp_pos (-rate*t)).le]

end
end MindFormal.PageReductions
