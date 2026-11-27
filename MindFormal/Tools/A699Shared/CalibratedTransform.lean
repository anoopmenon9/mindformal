import MindFormal.Tools.A699Shared.CalibratedAmplitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

def calibratedRadius (ν χ T : ℝ) : ℝ := Real.sqrt (T ^ 2 + χ ^ 2 / (2 * ν))

/-- The evaluated inverse-sine coordinate in RC7.5. Probabilistic uses
restrict it to the interval before awareness, where its derivative is
strictly positive. No continuation beyond that interval is asserted. -/
def calibratedTransform (ν χ T x : ℝ) : ℝ :=
  (Real.arcsin ((x - T) / calibratedRadius ν χ T) +
    Real.arcsin (T / calibratedRadius ν χ T)) / Real.sqrt (2 * ν)

theorem calibrated_radius_pos {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 < χ) (T : ℝ) :
    0 < calibratedRadius ν χ T := by
  unfold calibratedRadius
  apply Real.sqrt_pos.2
  exact add_pos_of_nonneg_of_pos (sq_nonneg T) (by positivity)

theorem calibrated_radius_sq {ν χ : ℝ} (hν : 0 < ν) (T : ℝ) :
    calibratedRadius ν χ T ^ 2 = T ^ 2 + χ ^ 2 / (2 * ν) := by
  exact Real.sq_sqrt (by positivity)

theorem calibrated_variance_radius {ν χ : ℝ} (hν : 0 < ν) (T x : ℝ) :
    calibratedVariance ν χ T x =
      2 * ν * (calibratedRadius ν χ T ^ 2 - (x - T) ^ 2) := by
  rw [calibrated_radius_sq hν]
  unfold calibratedVariance
  field_simp
  ring

theorem calibrated_transform_zero (ν χ T : ℝ) : calibratedTransform ν χ T 0 = 0 := by
  simp [calibratedTransform, neg_div]

/-- The positive variance domain lies strictly inside the inverse-sine
chart. Its square-root identity proves the exact derivative normalization. -/
theorem calibrated_chart {ν χ T x : ℝ} (hν : 0 < ν) (hχ : 0 < χ)
    (hv : 0 < calibratedVariance ν χ T x) :
    -1 < (x - T) / calibratedRadius ν χ T ∧
    (x - T) / calibratedRadius ν χ T < 1 ∧
    Real.sqrt (2 * ν) * calibratedRadius ν χ T *
      Real.sqrt (1 - ((x - T) / calibratedRadius ν χ T) ^ 2) =
      Real.sqrt (calibratedVariance ν χ T x) := by
  let R := calibratedRadius ν χ T
  have hR : 0 < R := calibrated_radius_pos hν hχ T
  have hrad : (x - T) ^ 2 < R ^ 2 := by
    rw [calibrated_variance_radius hν T x] at hv
    dsimp [R]
    nlinarith
  have hu : -1 < (x - T) / R ∧ (x - T) / R < 1 := by
    rw [lt_div_iff₀ hR, div_lt_iff₀ hR]
    constructor <;> nlinarith
  refine ⟨hu.1, hu.2, ?_⟩
  have hu2 : 0 ≤ 1 - ((x - T) / R) ^ 2 := by nlinarith [hu.1, hu.2]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt hu2,
    Real.sq_sqrt (show 0 ≤ 2 * ν by positivity), Real.sq_sqrt hv.le,
    calibrated_variance_radius hν T x]
  change 2 * ν * R ^ 2 * (1 - ((x - T) / R) ^ 2) =
    2 * ν * (R ^ 2 - (x - T) ^ 2)
  field_simp

/-- RC7.5's first derivative is the reciprocal of the actual calibrated
reference loading. Takes only positivity of the coefficients and variance,
and derives the identity from the printed inverse-sine formula. -/
theorem hasDerivAt_calibratedTransform {ν χ T x : ℝ} (hν : 0 < ν) (hχ : 0 < χ)
    (hv : 0 < calibratedVariance ν χ T x) :
    HasDerivAt (calibratedTransform ν χ T)
      (1 / Real.sqrt (calibratedVariance ν χ T x)) x := by
  obtain ⟨hl, hu, he⟩ := calibrated_chart hν hχ hv
  have h := (((Real.hasDerivAt_arcsin (ne_of_gt hl) (ne_of_lt hu)).comp x
    (((hasDerivAt_id x).sub_const T).div_const (calibratedRadius ν χ T))).add_const
      (Real.arcsin (T / calibratedRadius ν χ T))).div_const (Real.sqrt (2 * ν))
  convert h using 1
  · rfl
  · rw [← he]
    ring

theorem continuous_calibratedTransform (ν χ T : ℝ) :
    Continuous (calibratedTransform ν χ T) := by
  unfold calibratedTransform
  fun_prop

theorem hasDerivAt_calibratedVariance (ν χ T x : ℝ) :
    HasDerivAt (calibratedVariance ν χ T) (4 * ν * (T - x)) x := by
  convert (hasDerivAt_const x (χ ^ 2) |>.add
    ((hasDerivAt_id x).const_mul (4 * ν * T))).sub
      (((hasDerivAt_id x).pow 2).const_mul (2 * ν)) using 1
  · rfl
  · simp only [id_eq]
    ring

/-- The second derivative of the evaluated chart, on its open positive
variance domain. Together with the first derivative this proves the
generator cancellation, including its state-dependent Itô correction. -/
theorem hasDerivAt_calibratedTransform_deriv {ν χ T x : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hv : 0 < calibratedVariance ν χ T x) :
    HasDerivAt (deriv (calibratedTransform ν χ T))
      (-2 * ν * (T - x) / Real.sqrt (calibratedVariance ν χ T x) ^ 3) x := by
  have hs : Real.sqrt (calibratedVariance ν χ T x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hv)
  have hd := (((Real.hasDerivAt_sqrt (ne_of_gt hv)).comp x
    (hasDerivAt_calibratedVariance ν χ T x)).inv hs)
  have hc : Continuous (calibratedVariance ν χ T) := by
    unfold calibratedVariance
    fun_prop
  have he : deriv (calibratedTransform ν χ T) =ᶠ[𝓝 x]
      fun y ↦ (Real.sqrt (calibratedVariance ν χ T y))⁻¹ := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hv)] with y hy
    simpa only [one_div] using (hasDerivAt_calibratedTransform hν hχ hy).deriv
  convert hd.congr_of_eventuallyEq he using 1
  dsimp only [Function.comp_apply]
  field_simp
  ring

theorem calibrated_transform_generator {ν χ T x : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (hv : 0 < calibratedVariance ν χ T x) :
    ν * (T - x) * deriv (calibratedTransform ν χ T) x +
      calibratedVariance ν χ T x / 2 * deriv (deriv (calibratedTransform ν χ T)) x = 0 := by
  rw [(hasDerivAt_calibratedTransform hν hχ hv).deriv,
    (hasDerivAt_calibratedTransform_deriv hν hχ hv).deriv]
  have h := calibrated_drift_identity ν χ T T x
    (Real.sqrt (calibratedVariance ν χ T x))
    (ne_of_gt (Real.sqrt_pos.2 hv)) (Real.sq_sqrt hv.le)
  linear_combination h

/-- The closed comparison interval has strictly positive calibrated
variance, including its reflecting and absorbing endpoints. -/
theorem calibrated_variance_pos {ν χ α T x : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x ∈ Icc 0 α) :
    0 < calibratedVariance ν χ T x := by
  have h := (calibrated_variance_bounds (χ := χ) hν hα hT le_rfl hx.1).1
  rw [min_eq_left hx.2] at h
  exact (calibrated_margin hν hα hχ).2.trans_le h

/-- Evaluates the transform as the integral of its positive derivative.
This identity permits length ordering without termwise comparison of an
alternating probability series. It is derived, not a definition or premise. -/
theorem calibrated_transform_integral {ν χ α T x : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x ∈ Icc 0 α) :
    calibratedTransform ν χ T x =
      ∫ y in 0..x, 1 / Real.sqrt (calibratedVariance ν χ T y) := by
  have hp (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < calibratedVariance ν χ T y :=
    calibrated_variance_pos hν.le hα hχ hT ⟨hy.1, hy.2.trans hx.2⟩
  have hc : ContinuousOn (fun y ↦ 1 / Real.sqrt (calibratedVariance ν χ T y))
      (Icc 0 x) := by
    apply continuousOn_const.div
      (show ContinuousOn (fun y ↦ Real.sqrt (calibratedVariance ν χ T y)) (Icc 0 x)
        from (by unfold calibratedVariance; fun_prop))
    intro y hy
    exact ne_of_gt (Real.sqrt_pos.2 (hp y hy))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := x) (f := calibratedTransform ν χ T)
    (fun y hy ↦ hasDerivAt_calibratedTransform hν (calibrated_margin hν.le hα hχ).1
      (hp y (by simpa only [uIcc_of_le hx.1] using hy)))
    (hc.intervalIntegrable_of_Icc hx.1)
  simpa only [calibrated_transform_zero, sub_zero] using hi.symm

end
end MindFormal.A699Shared
