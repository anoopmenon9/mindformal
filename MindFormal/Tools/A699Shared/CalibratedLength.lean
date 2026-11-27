import MindFormal.Tools.A699Shared.CalibratedTransform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- The absorbing Brownian length of RC7.5, with its original physical
threshold and its original state-dependent calibration. -/
def calibratedLength (ν χ T α : ℝ) : ℝ := calibratedTransform ν χ T α

theorem continuousOn_calibrated_reciprocal {ν χ α T : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    ContinuousOn (fun x ↦ 1 / Real.sqrt (calibratedVariance ν χ T x)) (Icc 0 α) := by
  apply continuousOn_const.div
    (show ContinuousOn (fun x ↦ Real.sqrt (calibratedVariance ν χ T x)) (Icc 0 α)
      from (by unfold calibratedVariance; fun_prop))
  intro x hx
  exact ne_of_gt (Real.sqrt_pos.2 (calibrated_variance_pos hν hα hχ hT hx))

/-- The coordinate change is strictly increasing all the way from the
physical floor to awareness. Hence it preserves the first-hit event,
including contact at the endpoint. -/
theorem calibrated_transform_strictMono {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    StrictMonoOn (calibratedTransform ν χ T) (Icc 0 α) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 α)
    (continuous_calibratedTransform ν χ T).continuousOn
  intro x hx
  have hv := calibrated_variance_pos hν.le hα hχ hT (interior_subset hx)
  rw [(hasDerivAt_calibratedTransform hν (calibrated_margin hν.le hα hχ).1 hv).deriv]
  positivity

theorem calibrated_length_pos {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    0 < calibratedLength ν χ T α := by
  have h := calibrated_transform_strictMono hν hα.le hχ hT
    ⟨le_rfl, hα.le⟩ ⟨hα.le, le_rfl⟩ hα
  simpa only [calibrated_transform_zero, calibratedLength] using h

theorem calibrated_reciprocal_target_le {ν χ α T S x : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hTS : T ≤ S) (hx : x ∈ Icc 0 α) :
    1 / Real.sqrt (calibratedVariance ν χ S x) ≤
      1 / Real.sqrt (calibratedVariance ν χ T x) := by
  apply one_div_le_one_div_of_le
    (Real.sqrt_pos.2 (calibrated_variance_pos hν hα hχ hT hx))
  apply Real.sqrt_le_sqrt
  unfold calibratedVariance
  nlinarith [mul_nonneg (mul_nonneg hν hx.1) (sub_nonneg.2 hTS)]

theorem calibrated_reciprocal_target_lt {ν χ α T S x : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hTS : T < S) (hx : 0 < x) (hxa : x ≤ α) :
    1 / Real.sqrt (calibratedVariance ν χ S x) <
      1 / Real.sqrt (calibratedVariance ν χ T x) := by
  have hv := calibrated_variance_pos hν.le hα hχ hT ⟨hx.le, hxa⟩
  apply one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hv)
  apply Real.sqrt_lt_sqrt hv.le
  unfold calibratedVariance
  nlinarith [mul_pos (mul_pos hν hx) (sub_pos.2 hTS)]

/-- Larger nonnegative constant targets strictly shorten the transformed
absorbing interval for every positive threshold. This is proved by
integrating the strict loading order, not by ordering alternating terms. -/
theorem calibrated_length_strictAnti {ν χ α : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ) :
    StrictAntiOn (fun T ↦ calibratedLength ν χ T α) (Ici 0) := by
  intro T hT S hS hTS
  change calibratedTransform ν χ S α < calibratedTransform ν χ T α
  rw [calibrated_transform_integral hν hα.le hχ hS ⟨hα.le, le_rfl⟩,
    calibrated_transform_integral hν hα.le hχ hT ⟨hα.le, le_rfl⟩]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hα
    (continuousOn_calibrated_reciprocal hν.le hα.le hχ hS)
    (continuousOn_calibrated_reciprocal hν.le hα.le hχ hT)
  · intro x hx
    exact calibrated_reciprocal_target_le hν.le hα.le hχ hT hTS.le ⟨hx.1.le, hx.2⟩
  · exact ⟨α, ⟨hα.le, le_rfl⟩,
      calibrated_reciprocal_target_lt hν hα.le hχ hT hTS hα le_rfl⟩

/-- The zero target has the largest Brownian length, uniformly over all
nonnegative targets. This is the deterministic input to the uniform
positive passage floor, with the same calibration across histories. -/
theorem calibrated_length_le_zero_target {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    calibratedLength ν χ T α ≤ calibratedLength ν χ 0 α := by
  rcases hα.eq_or_lt with h | h
  · subst α
    simp [calibratedLength, calibrated_transform_zero]
  · exact (calibrated_length_strictAnti hν h hχ).antitoneOn
      (show (0 : ℝ) ∈ Ici 0 from by simp) hT hT

/-- A uniform chart bound used to charge preparation errors in RC7.9.
It applies to every point before awareness and includes both endpoints. -/
theorem calibrated_transform_le {ν χ α T x : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x ∈ Icc 0 α) :
    calibratedTransform ν χ T x ≤ x / Real.sqrt (χ ^ 2 - 2 * ν * α ^ 2) := by
  rw [calibrated_transform_integral hν hα hχ hT hx]
  have hc := (continuousOn_calibrated_reciprocal hν.le hα hχ hT).mono
    (Icc_subset_Icc le_rfl hx.2)
  have h := intervalIntegral.integral_mono_on (μ := volume) hx.1
    (hc.intervalIntegrable_of_Icc hx.1)
    (intervalIntegrable_const (a := 0) (b := x)
      (c := 1 / Real.sqrt (χ ^ 2 - 2 * ν * α ^ 2)))
    (fun y (hy : y ∈ Icc 0 x) ↦ by
      apply one_div_le_one_div_of_le
        (Real.sqrt_pos.2 (calibrated_margin hν.le hα hχ).2)
      apply Real.sqrt_le_sqrt
      have hb := (calibrated_variance_bounds (χ := χ) hν.le hα hT le_rfl hy.1).1
      simpa only [min_eq_left (hy.2.trans hx.2)] using hb)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div] using h

end
end MindFormal.A699Shared
