import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set

/-- RC7's variance before awareness. The target is the complete normalized
activity target, not the raw input of the sought row. -/
def calibratedVariance (ν χ T x : ℝ) : ℝ := χ ^ 2 + 4 * ν * T * x - 2 * ν * x ^ 2

/-- The physical loading rule clips only its activity argument at awareness.
It does not cap the actual activity or change the physical reflection. -/
def calibratedAmplitude (ν χ α T x : ℝ) : ℝ :=
  Real.sqrt (calibratedVariance ν χ T (min x α))

/-- Takes the printed calibration and nonnegative rate and threshold.
Provides strict positivity of its uniform variance floor. -/
theorem calibrated_margin {ν χ α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) :
    0 < χ ∧ 0 < χ ^ 2 - 2 * ν * α ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * ν by positivity)
  have hp : 0 ≤ Real.sqrt (2 * ν) * α := by positivity
  have hc : 0 < χ := hp.trans_lt hχ
  refine ⟨hc, ?_⟩
  have hm : (Real.sqrt (2 * ν) * α) ^ 2 < χ ^ 2 :=
    sq_lt_sq₀ hp hc.le |>.2 hχ
  nlinarith [sq_nonneg α]

/-- Uniform bounds for the actual, clipped state-dependent variance.
The upper target bound may be instantiated with `1-g`; all physical
activities, including those above awareness, remain in the statement. -/
theorem calibrated_variance_bounds {ν χ α T U x : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hT : 0 ≤ T) (hTU : T ≤ U) (hx : 0 ≤ x) :
    χ ^ 2 - 2 * ν * α ^ 2 ≤ calibratedVariance ν χ T (min x α) ∧
      calibratedVariance ν χ T (min x α) ≤ χ ^ 2 + 4 * ν * U * α := by
  have hy : 0 ≤ min x α := le_min hx hα
  have hya : min x α ≤ α := min_le_right _ _
  have hy2 : (min x α) ^ 2 ≤ α ^ 2 := sq_le_sq₀ hy hα |>.2 hya
  have hprod : 0 ≤ 4 * ν * T * min x α := by positivity
  have hbound : T * min x α ≤ U * α := mul_le_mul hTU hya hy (hT.trans hTU)
  unfold calibratedVariance
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hy2 hν]
  · nlinarith [mul_le_mul_of_nonneg_left hbound hν,
      mul_nonneg hν (sq_nonneg (min x α))]

/-- The loading is bounded away from zero uniformly in the actual state,
and is bounded above whenever the complete target is. This verifies the
nonvanishing calibration without replacing it by constant noise. -/
theorem calibrated_amplitude_bounds {ν χ α T U x : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hTU : T ≤ U) (hx : 0 ≤ x) :
    0 < Real.sqrt (χ ^ 2 - 2 * ν * α ^ 2) ∧
    Real.sqrt (χ ^ 2 - 2 * ν * α ^ 2) ≤ calibratedAmplitude ν χ α T x ∧
    calibratedAmplitude ν χ α T x ≤ Real.sqrt (χ ^ 2 + 4 * ν * U * α) := by
  have hb := calibrated_variance_bounds (χ := χ) hν hα hT hTU hx
  exact ⟨Real.sqrt_pos.2 (calibrated_margin hν hα hχ).2,
    Real.sqrt_le_sqrt hb.1, Real.sqrt_le_sqrt hb.2⟩

/-- Before awareness the clipping has no effect. Squaring the positive
loading recovers exactly the calibrated variance polynomial. -/
theorem calibrated_amplitude_sq {ν χ α T x : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : 0 ≤ x) (hxa : x ≤ α) :
    calibratedAmplitude ν χ α T x ^ 2 = calibratedVariance ν χ T x := by
  have hb := (calibrated_variance_bounds (χ := χ) hν hα hT le_rfl hx).1
  rw [min_eq_left hxa] at hb
  simpa only [calibratedAmplitude, min_eq_left hxa] using
    Real.sq_sqrt ((calibrated_margin hν hα hχ).2.le.trans hb)

/-- Algebraic drift cancellation for the fixed reference transform.
The two derivative values are the proved derivatives supplied by
`CalibratedTransform`; this identity also evaluates the entire residual
when the actual complete target differs from the reference target. -/
theorem calibrated_drift_identity (ν χ T A x γ : ℝ)
    (hγ : γ ≠ 0) (hγsq : γ ^ 2 = calibratedVariance ν χ T x) :
    ν * (A - x) / γ + (1 / 2 : ℝ) * calibratedVariance ν χ A x *
        (-2 * ν * (T - x) / γ ^ 3) =
      ν * (χ ^ 2 + 2 * ν * x ^ 2) / γ ^ 3 * (A - T) := by
  unfold calibratedVariance at *
  field_simp
  rw [hγsq]
  ring

/-- Exact factorization of the loading mismatch for the same original
Brownian driver. Both square roots must be positive, as established by
the calibration bounds; no independent comparison noise is introduced. -/
theorem calibrated_loading_identity (ν T A x γ η : ℝ)
    (hγ : 0 < γ) (hη : 0 < η)
    (hsq : η ^ 2 - γ ^ 2 = 4 * ν * x * (A - T)) :
    η / γ - 1 = 4 * ν * x * (A - T) / (γ * (η + γ)) := by
  have hsum : η + γ ≠ 0 := ne_of_gt (add_pos hη hγ)
  field_simp
  nlinarith

end
end MindFormal.A699Shared
