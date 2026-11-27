import MindFormal.Tools.CalibrationTransfer.Worlds
import Mathlib
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory Set
open scoped ENNReal

/-- A single accessible report cannot lie within epsilon<1/2 of both
posteriors. This permits negative epsilon as well as the usual tolerance. -/
theorem accuracy_disjoint {Ω : Type*} (J : Ω → ℝ) {ε : ℝ} (hε : ε < 1 / 2) :
    Disjoint {ω | |J ω - 1| ≤ ε} {ω | |J ω| ≤ ε} := by
  rw [Set.disjoint_left]
  intro ω h1 h0
  change |J ω - 1| ≤ ε at h1
  change |J ω| ≤ ε at h0
  have ha := (abs_le.mp h1).1
  have hb := (abs_le.mp h0).2
  linarith

theorem accuracy_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → ℝ) (hJ : Measurable J)
    {ε : ℝ} (hε : ε < 1 / 2) :
    μ.real {ω | |J ω - 1| ≤ ε} + μ.real {ω | |J ω| ≤ ε} ≤ 1 ∧
      (μ.real {ω | |J ω - 1| ≤ ε} ≤ 1 / 2 ∨
        μ.real {ω | |J ω| ≤ ε} ≤ 1 / 2) := by
  have hB := measurableSet_le hJ.abs (measurable_const (a := ε))
  have hu := measureReal_union (accuracy_disjoint J hε) hB (μ := μ)
  have hb : μ.real ({ω | |J ω - 1| ≤ ε} ∪ {ω | |J ω| ≤ ε}) ≤ 1 := measureReal_le_one
  refine ⟨by linarith, ?_⟩
  by_contra hn
  push Not at hn
  linarith [hn.1,hn.2]

theorem absolute_error_pointwise (J : ℝ) : 1 ≤ |J - 1| + |J| := by
  have h := abs_sub (J - 1) J
  norm_num at h
  linarith

/-- Extended nonnegative expectations avoid any unprinted moment premise.
Infinite expected errors satisfy the same information lower bound. -/
def expectedError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Ω → ℝ) (p : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal |J ω - p| ∂μ

theorem expected_error_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → ℝ) (hJ : Measurable J) :
    1 ≤ expectedError μ J 1 + expectedError μ J 0 := by
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ ω, ENNReal.ofReal |J ω - 1| + ENNReal.ofReal |J ω| ∂μ := by
      apply lintegral_mono
      intro ω
      have hh := ENNReal.ofReal_le_ofReal (absolute_error_pointwise (J ω))
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] using hh
    _ = expectedError μ J 1 + expectedError μ J 0 := by
      rw [lintegral_add_left ((hJ.sub_const 1).abs.ennreal_ofReal)]
      simp only [expectedError, sub_zero]

theorem expected_error_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → ℝ) (hJ : Measurable J) :
    (1 / 2 : ℝ≥0∞) ≤ expectedError μ J 1 ∨
      (1 / 2 : ℝ≥0∞) ≤ expectedError μ J 0 := by
  have hs := expected_error_sum μ J hJ
  by_contra hn
  push Not at hn
  have hh : expectedError μ J 1 + expectedError μ J 0 < (1 / 2 : ℝ≥0∞) + 1 / 2 :=
    ENNReal.add_lt_add hn.1 hn.2
  have ht : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [ENNReal.div_add_div_same]
    norm_num only [one_add_one_eq_two]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [ht] at hh
  exact (not_lt_of_ge hs) hh

/-- Sharpness is supplied by an external information-level report. No
native activity trajectory is asserted to realize the constant function. -/
theorem external_half_sharp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    expectedError μ (fun _ : Ω ↦ (1 / 2 : ℝ)) 1 = 1 / 2 ∧
      expectedError μ (fun _ : Ω ↦ (1 / 2 : ℝ)) 0 = 1 / 2 := by
  simp only [expectedError]
  norm_num only [sub_zero, show |(1 / 2 : ℝ) - 1| = 1 / 2 by norm_num,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end
end MindFormal.CalibrationTransfer
