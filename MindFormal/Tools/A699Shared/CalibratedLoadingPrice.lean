import MindFormal.Tools.A699Shared.CalibratedChartIto
import MindFormal.Tools.A699Shared.StoppedCoordinateRow
import MindFormal.Tools.A699Shared.OriginalExcursion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

theorem calibrated_residual_bound {ν χ α T U x δ : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x ∈ Icc 0 α) (hδ : |U - T| ≤ δ) :
    |calibratedResidual ν χ α T U x| ≤ calibratedDriftConstant ν χ α * δ := by
  have hg := calibrated_amplitude_bounds hν hα hχ hT le_rfl hx.1
  have hb := calibrated_drift_coefficient_bound hν hα hχ hx hg.2.1
  rw [calibratedResidual, abs_mul, abs_of_nonneg hb.1]
  exact mul_le_mul hb.2 hδ (abs_nonneg _) (hb.1.trans hb.2)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The normalized row minus the stopped original unit coordinate has
RC7's loading-error energy on the complete-target enclosure event. The
normalized coefficients are the conclusion of `calibrated_chart_ito`;
this adapter constructs the difference row and derives its entire energy,
with no cardinality factor or independent replacement noise. -/
theorem calibrated_loading_difference_energy {H : ℝ≥0}
    (rY : OriginalRow ℱ μ H J) (j₀ : J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (U X : ℝ≥0 → Ω → ℝ) (G : Set Ω) {ν χ α T δ : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    (hrY : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H), rY j (s, ω) =
      if s ≤ τ ω then if j = j₀ then calibratedAmplitude ν χ α (U s ω) (X s ω) /
        calibratedAmplitude ν χ α T (X s ω) else 0 else 0)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → ∀ s ≤ H,
      X s ω ∈ Icc 0 α ∧ 0 ≤ U s ω ∧ |U s ω - T| ≤ δ) :
    ∀ᵐ ω ∂μ, ω ∈ G → ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      ∑ j, ((rY - stoppedCoordinateRow (μ := μ) H j₀ hτ) j (s, ω)) ^ 2 ≤
        (calibratedLoadingConstant ν χ α * δ) ^ 2 := by
  let q := stoppedCoordinateRow (μ := μ) H j₀ hτ
  have hq := ae_all_iff.mpr fun j ↦
    original_row_sections (stoppedCoordinateRow_coeff (μ := μ) H j₀ hτ j)
  have hd := ae_all_iff.mpr fun j ↦ original_row_sections (original_row_sub_coeff rY q j)
  filter_upwards [ae_all_iff.mpr hrY, hq, hd, hG] with ω hy hq hd hg hω
  filter_upwards [ae_all_iff.mpr hy, ae_all_iff.mpr hq, ae_all_iff.mpr hd,
    ae_restrict_mem measurableSet_Ioc] with s hy hq hd hs
  have he (j : J) : (rY - q) j (s, ω) = if s ≤ τ ω then if j = j₀ then
      calibratedAmplitude ν χ α (U s ω) (X s ω) /
        calibratedAmplitude ν χ α T (X s ω) - 1 else 0 else 0 := by
    rw [hd j, hy j, hq j]
    split_ifs <;> ring
  change ∑ j, ((rY - q) j (s, ω)) ^ 2 ≤ _
  simp_rw [he]
  by_cases ht : s ≤ τ ω
  · simp only [ite_eq_left ht, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hdata := hg hω s hs.2
    have hb := (calibrated_mismatch_bounds hν hα hχ hT hdata.2.1 hdata.1 hdata.2.2).2
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hb)).2 hb
  · simp only [ite_eq_right ht, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact sq_nonneg _

end
end MindFormal.A699Shared
