import MindFormal.Tools.A699Shared.CalibratedAmplitude
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set

def calibratedMarginRoot (ν χ α : ℝ) : ℝ := Real.sqrt (χ ^ 2 - 2 * ν * α ^ 2)
def calibratedDriftConstant (ν χ α : ℝ) : ℝ :=
  ν * (χ ^ 2 + 2 * ν * α ^ 2) / calibratedMarginRoot ν χ α ^ 3
def calibratedLoadingConstant (ν χ α : ℝ) : ℝ :=
  2 * ν * α / calibratedMarginRoot ν χ α ^ 2

theorem calibrated_drift_coefficient_bound {ν χ α x γ : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hx : x ∈ Icc 0 α) (hγ : calibratedMarginRoot ν χ α ≤ γ) :
    0 ≤ ν * (χ ^ 2 + 2 * ν * x ^ 2) / γ ^ 3 ∧
      ν * (χ ^ 2 + 2 * ν * x ^ 2) / γ ^ 3 ≤ calibratedDriftConstant ν χ α := by
  have hm : 0 < calibratedMarginRoot ν χ α :=
    Real.sqrt_pos.2 (calibrated_margin hν hα hχ).2
  have hp : 0 < γ := hm.trans_le hγ
  have hx2 : x ^ 2 ≤ α ^ 2 := (sq_le_sq₀ hx.1 hα).2 hx.2
  refine ⟨by positivity, ?_⟩
  apply div_le_div₀ (by positivity) _ (pow_pos hm 3) (pow_le_pow_left₀ hm.le hγ 3)
  nlinarith [mul_nonneg hν (sub_nonneg.2 hx2)]

theorem calibrated_loading_coefficient_bound {ν χ α x γ η : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hx : x ∈ Icc 0 α) (hγ : calibratedMarginRoot ν χ α ≤ γ)
    (hη : calibratedMarginRoot ν χ α ≤ η) :
    0 ≤ 4 * ν * x / (γ * (η + γ)) ∧
      4 * ν * x / (γ * (η + γ)) ≤ calibratedLoadingConstant ν χ α := by
  let d := calibratedMarginRoot ν χ α
  have hd : 0 < d := Real.sqrt_pos.2 (calibrated_margin hν hα hχ).2
  have hgp : 0 < γ := hd.trans_le hγ
  have hep : 0 < η := hd.trans_le hη
  have hden : 2 * d ^ 2 ≤ γ * (η + γ) := by
    have h1 := mul_le_mul hγ (add_le_add hη hγ) (by positivity : 0 ≤ d + d) hgp.le
    nlinarith
  refine ⟨div_nonneg (mul_nonneg (by positivity) hx.1) (by positivity), ?_⟩
  have h := div_le_div₀ (show 0 ≤ 4 * ν * α by positivity)
    (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ 4 * ν))
    (show 0 < 2 * d ^ 2 by positivity) hden
  unfold calibratedLoadingConstant
  change _ ≤ 2 * ν * α / d ^ 2
  convert h using 1
  ring

/-- RC7.8's two uniform mismatch charges, evaluated on the actual
state-dependent loading and the fixed reference chart. Both targets use
the same original scalar source; the full target discrepancy is the only
error input. No noise covariance or independent replacement is supplied. -/
theorem calibrated_mismatch_bounds {ν χ α T A x δ : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hx : x ∈ Icc 0 α) (hδ : |A - T| ≤ δ) :
    |ν * (A - x) / calibratedAmplitude ν χ α T x +
      (1 / 2 : ℝ) * calibratedVariance ν χ A x *
        (-2 * ν * (T - x) / calibratedAmplitude ν χ α T x ^ 3)| ≤
      calibratedDriftConstant ν χ α * δ ∧
    |calibratedAmplitude ν χ α A x / calibratedAmplitude ν χ α T x - 1| ≤
      calibratedLoadingConstant ν χ α * δ := by
  let γ := calibratedAmplitude ν χ α T x
  let η := calibratedAmplitude ν χ α A x
  have hg := calibrated_amplitude_bounds hν hα hχ hT le_rfl hx.1
  have he := calibrated_amplitude_bounds hν hα hχ hA le_rfl hx.1
  have hgp : 0 < γ := hg.1.trans_le hg.2.1
  have hep : 0 < η := he.1.trans_le he.2.1
  have hgs : γ ^ 2 = calibratedVariance ν χ T x :=
    calibrated_amplitude_sq hν hα hχ hT hx.1 hx.2
  have hes : η ^ 2 = calibratedVariance ν χ A x :=
    calibrated_amplitude_sq hν hα hχ hA hx.1 hx.2
  constructor
  · change |ν * (A - x) / γ + (1 / 2 : ℝ) * calibratedVariance ν χ A x *
      (-2 * ν * (T - x) / γ ^ 3)| ≤ _
    rw [calibrated_drift_identity ν χ T A x γ hgp.ne' hgs, abs_mul]
    have hb := calibrated_drift_coefficient_bound hν hα hχ hx hg.2.1
    rw [abs_of_nonneg hb.1]
    exact mul_le_mul hb.2 hδ (abs_nonneg _) (hb.1.trans hb.2)
  · change |η / γ - 1| ≤ _
    have hsq : η ^ 2 - γ ^ 2 = 4 * ν * x * (A - T) := by
      rw [hes, hgs]
      unfold calibratedVariance
      ring
    rw [calibrated_loading_identity ν T A x γ η hgp hep hsq]
    have hr : 4 * ν * x * (A - T) / (γ * (η + γ)) =
        (4 * ν * x / (γ * (η + γ))) * (A - T) := by ring
    rw [hr, abs_mul]
    have hb := calibrated_loading_coefficient_bound hν hα hχ hx hg.2.1 he.2.1
    rw [abs_of_nonneg hb.1]
    exact mul_le_mul hb.2 hδ (abs_nonneg _) (hb.1.trans hb.2)

end
end MindFormal.A699Shared
