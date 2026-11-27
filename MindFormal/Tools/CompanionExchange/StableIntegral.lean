import MindFormal.Tools.ReceiptTiming.ConstantVariation

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory

/-- Stable scalar propagation pays an original continuous additive noise
path twice, independently of the relaxation rate and horizon. -/
theorem stable_noise_bound {H ν A b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (e w f : ℝ → ℝ)
    (he : ContinuousOn e (Icc 0 H)) (hw : ContinuousOn w (Icc 0 H))
    (hf : IntervalIntegrable f volume 0 H) (hzero : e 0 = w 0)
    (heq : ∀ t ∈ Icc 0 H, e t - e 0 =
      (∫ s in (0 : ℝ)..t, -ν * e s + f s) + (w t - w 0))
    (hforce : ∀ t ∈ Ioo 0 H, |f t| ≤ A)
    (hnoise : ∀ t ∈ Icc 0 H, |w t| ≤ b) :
    |e H| ≤ H * A + 2 * b := by
  let y := fun t ↦ e t - w t
  let g := fun t ↦ f t - ν * w t
  let k := fun t ↦ Real.exp (-ν * (H - t))
  have hg : IntervalIntegrable g volume 0 H :=
    hf.sub ((hw.intervalIntegrable_of_Icc hH).const_mul ν)
  have hyq : ∀ t ∈ Icc 0 H, y t - y 0 = ∫ s in (0 : ℝ)..t, -ν * y s + g s := by
    intro t ht
    have hi := heq t ht
    have hh : (∫ s in (0 : ℝ)..t, -ν * y s + g s) =
        ∫ s in (0 : ℝ)..t, -ν * e s + f s := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [y, g]
      ring
    rw [hh]
    dsimp [y]
    linarith
  have hy0 : y 0 = 0 := sub_eq_zero.mpr hzero
  have hv := ReceiptTiming.constant_variation hH ν y g (he.sub hw) hg hyq
  rw [hy0, mul_zero, zero_add] at hv
  have hk (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ k t ∧ k t ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sub_nonneg.mpr ht.2)
  have hki : IntervalIntegrable k volume 0 H := (by fun_prop : Continuous k).intervalIntegrable _ _
  have hmass : ∫ t in (0 : ℝ)..H, k t * ν = 1 - Real.exp (-ν * H) := by
    have hd (t : ℝ) : HasDerivAt k (k t * ν) t := by
      convert ((((hasDerivAt_id t).const_sub H).const_mul (-ν)).exp) using 1 <;>
        dsimp [k]; ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (hki.mul_const ν)
    simpa [k] using hh
  have hforceInt : |∫ t in (0 : ℝ)..H, k t * f t| ≤ H * A := by
    apply (intervalIntegral.abs_integral_le_integral_abs hH).trans
    calc
      (∫ t in (0 : ℝ)..H, |k t * f t|) ≤ ∫ _t in (0 : ℝ)..H, A := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hH
          (hf.continuousOn_mul (by fun_prop)).norm intervalIntegrable_const
        intro t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk t ⟨ht.1.le, ht.2.le⟩).1]
        exact (mul_le_mul_of_nonneg_left (hforce t ht) (hk t ⟨ht.1.le, ht.2.le⟩).1).trans
          (by nlinarith [(hk t ⟨ht.1.le, ht.2.le⟩).2])
      _ = H * A := by simp
  have hnoiseInt : |∫ t in (0 : ℝ)..H, k t * (ν * w t)| ≤ b := by
    apply (intervalIntegral.abs_integral_le_integral_abs hH).trans
    calc
      (∫ t in (0 : ℝ)..H, |k t * (ν * w t)|) ≤
          ∫ t in (0 : ℝ)..H, (k t * ν) * b := by
        apply intervalIntegral.integral_mono_on hH
          (((hw.intervalIntegrable_of_Icc hH).const_mul ν).continuousOn_mul (by fun_prop)).norm
          ((hki.mul_const ν).mul_const b)
        intro t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk t ht).1, abs_of_nonneg hν]
        nlinarith [mul_le_mul_of_nonneg_left (hnoise t ht) (mul_nonneg (hk t ht).1 hν)]
      _ = (1 - Real.exp (-ν * H)) * b := by
        rw [intervalIntegral.integral_mul_const, hmass]
      _ ≤ b := by nlinarith [Real.exp_pos (-ν * H)]
  have hsplit : (∫ t in (0 : ℝ)..H, k t * g t) =
      (∫ t in (0 : ℝ)..H, k t * f t) - ∫ t in (0 : ℝ)..H, k t * (ν * w t) := by
    rw [← intervalIntegral.integral_sub
      (hf.continuousOn_mul (by fun_prop))
      (((hw.intervalIntegrable_of_Icc hH).const_mul ν).continuousOn_mul (by fun_prop))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  change y H = ∫ t in (0 : ℝ)..H, k t * g t at hv
  rw [hsplit] at hv
  have hyb : |y H| ≤ H * A + b := by
    rw [hv]
    exact (abs_sub _ _).trans (add_le_add hforceInt hnoiseInt)
  calc
    |e H| = |y H + w H| := by congr 1; dsimp [y]; ring
    _ ≤ |y H| + |w H| := abs_add_le _ _
    _ ≤ H * A + 2 * b := by linarith [hnoise H ⟨hH, le_rfl⟩]

end
end MindFormal.CompanionExchange
