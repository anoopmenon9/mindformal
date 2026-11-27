import MindFormal.Tools.A699Shared.CalibratedLength
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set

/-- The globally smooth inverse-chart expression. Its use as an inverse
is restricted to the reflecting/absorbing interval; the sinusoidal
continuation is only a test function for original-row Itô. -/
def calibratedInverse (ν χ T y : ℝ) : ℝ :=
  T + calibratedRadius ν χ T * Real.sin
    (Real.sqrt (2 * ν) * y - Real.arcsin (T / calibratedRadius ν χ T))

theorem calibrated_chart_angle {ν : ℝ} (hν : 0 < ν) (χ T x : ℝ) :
    Real.sqrt (2 * ν) * calibratedTransform ν χ T x -
      Real.arcsin (T / calibratedRadius ν χ T) =
        Real.arcsin ((x - T) / calibratedRadius ν χ T) := by
  have hn : Real.sqrt (2 * ν) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  unfold calibratedTransform
  field_simp
  ring

theorem calibrated_inverse_transform {ν χ T x : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hv : 0 < calibratedVariance ν χ T x) :
    calibratedInverse ν χ T (calibratedTransform ν χ T x) = x := by
  obtain ⟨hl, hu, _⟩ := calibrated_chart hν hχ hv
  unfold calibratedInverse
  rw [calibrated_chart_angle hν, Real.sin_arcsin hl.le hu.le]
  have hR : calibratedRadius ν χ T ≠ 0 := ne_of_gt (calibrated_radius_pos hν hχ T)
  field_simp
  ring

theorem calibrated_inverse_smooth (ν χ T : ℝ) :
    ContDiff ℝ 2 (calibratedInverse ν χ T) := by
  unfold calibratedInverse
  fun_prop

theorem hasDerivAt_calibratedInverse (ν χ T y : ℝ) :
    HasDerivAt (calibratedInverse ν χ T)
      (Real.sqrt (2 * ν) * calibratedRadius ν χ T * Real.cos
        (Real.sqrt (2 * ν) * y - Real.arcsin (T / calibratedRadius ν χ T))) y := by
  convert ((((hasDerivAt_id y).const_mul (Real.sqrt (2 * ν))).sub_const
    (Real.arcsin (T / calibratedRadius ν χ T))).sin.const_mul
      (calibratedRadius ν χ T)).const_add T using 1
  · rfl
  · dsimp only [id_eq]
    ring

theorem calibrated_inverse_deriv (ν χ T y : ℝ) :
    deriv (calibratedInverse ν χ T) y =
      Real.sqrt (2 * ν) * calibratedRadius ν χ T * Real.cos
        (Real.sqrt (2 * ν) * y - Real.arcsin (T / calibratedRadius ν χ T)) :=
  (hasDerivAt_calibratedInverse ν χ T y).deriv

theorem calibrated_inverse_second {ν : ℝ} (hν : 0 ≤ ν) (χ T y : ℝ) :
    deriv (deriv (calibratedInverse ν χ T)) y =
      2 * ν * (T - calibratedInverse ν χ T y) := by
  have he : deriv (calibratedInverse ν χ T) = fun y ↦
      Real.sqrt (2 * ν) * calibratedRadius ν χ T * Real.cos
        (Real.sqrt (2 * ν) * y - Real.arcsin (T / calibratedRadius ν χ T)) :=
    funext (calibrated_inverse_deriv ν χ T)
  rw [he]
  have hd := ((((hasDerivAt_id y).const_mul (Real.sqrt (2 * ν))).sub_const
    (Real.arcsin (T / calibratedRadius ν χ T))).cos.const_mul
      (Real.sqrt (2 * ν) * calibratedRadius ν χ T)).deriv
  simp only [id_eq] at hd
  rw [hd]
  dsimp only [calibratedInverse]
  have hs : Real.sqrt (2 * ν) ^ 2 = 2 * ν := Real.sq_sqrt (by positivity)
  linear_combination -calibratedRadius ν χ T *
    Real.sin (Real.sqrt (2 * ν) * y - Real.arcsin (T / calibratedRadius ν χ T)) * hs

theorem calibrated_inverse_deriv_transform {ν χ T x : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hv : 0 < calibratedVariance ν χ T x) :
    deriv (calibratedInverse ν χ T) (calibratedTransform ν χ T x) =
      Real.sqrt (calibratedVariance ν χ T x) := by
  rw [calibrated_inverse_deriv, calibrated_chart_angle hν, Real.cos_arcsin]
  exact (calibrated_chart hν hχ hv).2.2

theorem calibrated_inverse_deriv_bound {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 < χ)
    (T y : ℝ) :
    |deriv (calibratedInverse ν χ T) y| ≤
      Real.sqrt (2 * ν) * calibratedRadius ν χ T := by
  rw [calibrated_inverse_deriv, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (calibrated_radius_pos hν hχ T).le)]
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.sqrt_nonneg _) (calibrated_radius_pos hν hχ T).le)
    (Real.abs_cos_le_one _)

/-- Every point of the transformed closed interval comes from a unique
physical state before awareness. This constructs the inverse on the whole
interval, including the reflecting and absorbing endpoints. -/
theorem calibrated_transform_surjective (ν χ T : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {y : ℝ} (hy : y ∈ Icc 0 (calibratedLength ν χ T α)) :
    ∃ x ∈ Icc 0 α, calibratedTransform ν χ T x = y := by
  apply intermediate_value_Icc hα (continuous_calibratedTransform ν χ T).continuousOn
  simpa only [calibrated_transform_zero, calibratedLength] using hy

theorem calibrated_inverse_range {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    {y : ℝ} (hy : y ∈ Icc 0 (calibratedLength ν χ T α)) :
    calibratedInverse ν χ T y ∈ Icc 0 α ∧
      calibratedTransform ν χ T (calibratedInverse ν χ T y) = y := by
  obtain ⟨x, hx, rfl⟩ := calibrated_transform_surjective ν χ T hα hy
  rw [calibrated_inverse_transform hν (calibrated_margin hν.le hα hχ).1
    (calibrated_variance_pos hν.le hα hχ hT hx)]
  exact ⟨hx, rfl⟩

theorem calibrated_inverse_loading {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    {y : ℝ} (hy : y ∈ Icc 0 (calibratedLength ν χ T α)) :
    deriv (calibratedInverse ν χ T) y =
      calibratedAmplitude ν χ α T (calibratedInverse ν χ T y) := by
  obtain ⟨x, hx, rfl⟩ := calibrated_transform_surjective ν χ T hα hy
  have hc := (calibrated_margin hν.le hα hχ).1
  have hv := calibrated_variance_pos hν.le hα hχ hT hx
  rw [calibrated_inverse_transform hν hc hv,
    calibrated_inverse_deriv_transform hν hc hv]
  simp only [calibratedAmplitude, min_eq_left hx.2]

theorem calibrated_inverse_zero {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 < χ) (T : ℝ) :
    calibratedInverse ν χ T 0 = 0 := by
  have hv : 0 < calibratedVariance ν χ T 0 := by
    simpa [calibratedVariance] using sq_pos_of_pos hχ
  simpa only [calibrated_transform_zero] using calibrated_inverse_transform hν hχ hv

theorem calibrated_inverse_deriv_zero {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 < χ) (T : ℝ) :
    deriv (calibratedInverse ν χ T) 0 = χ := by
  have hv : 0 < calibratedVariance ν χ T 0 := by
    simpa [calibratedVariance] using sq_pos_of_pos hχ
  simpa [calibrated_transform_zero, calibratedVariance, Real.sqrt_sq hχ.le] using
    calibrated_inverse_deriv_transform hν hχ hv

end
end MindFormal.A699Shared
