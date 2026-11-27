import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! A time-dependent target discrepancy is integrated at its actual
rate, retaining the exponential decay of the entering discrepancy. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory

theorem convolution_envelope {ν x y t d : ℝ} {T R f : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hT : IntervalIntegrable T volume 0 t)
    (hR : IntervalIntegrable R volume 0 t) (hf : IntervalIntegrable f volume 0 t)
    (hd : |x - y| ≤ d) (he : ∀ s ∈ Icc 0 t, |T s - R s| ≤ f s) :
    |expConv ν x T t - expConv ν y R t| ≤ expConv ν d f t := by
  have hc : Continuous (fun s : ℝ => Real.exp (-ν * (t - s))) := by fun_prop
  have hiT := hT.continuousOn_mul hc.continuousOn
  have hiR := hR.continuousOn_mul hc.continuousOn
  have hid : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * T s) -
      (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * R s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s) := by
    rw [← intervalIntegral.integral_sub hiT hiR]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have ha : |∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s)| ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * |T s - R s| := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans_eq
    apply intervalIntegral.integral_congr
    intro s _
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * |T s - R s|) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * f s := by
    apply intervalIntegral.integral_mono_on ht
      ((hT.sub hR).abs.continuousOn_mul hc.continuousOn)
      (hf.continuousOn_mul hc.continuousOn)
    intro s hs
    exact mul_le_mul_of_nonneg_left (he s hs) (Real.exp_pos _).le
  have hz : |Real.exp (-ν * t) * (x - y)| ≤ Real.exp (-ν * t) * d := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
  rw [expConv_eq, expConv_eq, expConv_eq]
  have hr : Real.exp (-ν * t) * x + ν *
      (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * T s) -
      (Real.exp (-ν * t) * y + ν *
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * R s) =
      Real.exp (-ν * t) * (x - y) + ν *
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s) := by rw [← hid]; ring
  rw [hr]
  apply (abs_add_le _ _).trans
  apply add_le_add hz
  rw [abs_mul, abs_of_pos hν]
  exact mul_le_mul_of_nonneg_left (ha.trans hm) hν.le

theorem convolution_envelope_ae {ν x y t d : ℝ} {T R f : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hT : IntervalIntegrable T volume 0 t)
    (hR : IntervalIntegrable R volume 0 t) (hf : IntervalIntegrable f volume 0 t)
    (hd : |x - y| ≤ d) (he : ∀ᵐ s ∂volume, s ∈ Icc 0 t → |T s - R s| ≤ f s) :
    |expConv ν x T t - expConv ν y R t| ≤ expConv ν d f t := by
  have hc : Continuous (fun s : ℝ => Real.exp (-ν * (t - s))) := by fun_prop
  have hiT := hT.continuousOn_mul hc.continuousOn
  have hiR := hR.continuousOn_mul hc.continuousOn
  have hid : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * T s) -
      (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * R s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s) := by
    rw [← intervalIntegral.integral_sub hiT hiR]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have ha : |∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s)| ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * |T s - R s| := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans_eq
    apply intervalIntegral.integral_congr
    intro s _
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * |T s - R s|) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * f s := by
    apply intervalIntegral.integral_mono_ae_restrict ht
      ((hT.sub hR).abs.continuousOn_mul hc.continuousOn)
      (hf.continuousOn_mul hc.continuousOn)
    change ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Real.exp (-ν * (t - s)) * |T s - R s| ≤ Real.exp (-ν * (t - s)) * f s
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [he] with s hs hst
    exact mul_le_mul_of_nonneg_left (hs hst) (Real.exp_pos _).le
  have hz : |Real.exp (-ν * t) * (x - y)| ≤ Real.exp (-ν * t) * d := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
  rw [expConv_eq, expConv_eq, expConv_eq]
  have hr : Real.exp (-ν * t) * x + ν *
      (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * T s) -
      (Real.exp (-ν * t) * y + ν *
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * R s) =
      Real.exp (-ν * t) * (x - y) + ν *
      ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * (T s - R s) := by rw [← hid]; ring
  rw [hr]
  apply (abs_add_le _ _).trans
  apply add_le_add hz
  rw [abs_mul, abs_of_pos hν]
  exact mul_le_mul_of_nonneg_left (ha.trans hm) hν.le

end
end MindFormal.A881MovingReturn
