import MindFormal.Tools.GroupsWorld.CovarianceDensity
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Cauchy–Schwarz controls the L¹ sum of original cross-energies.
Neither the number of original sources nor a correlation rank appears. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

def crossEnergy {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) (z : ℝ≥0 × Ω) : ℝ≥0∞ :=
  ∑' j, ‖f j z * g j z‖ₑ

theorem crossEnergy_measurable {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    Measurable[ℱ.predictable] (crossEnergy f g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact Measurable.tsum fun j ↦ ((Lp.stronglyMeasurable (f j)).measurable.mul
    (Lp.stronglyMeasurable (g j)).measurable).enorm

/-- The full Hilbert row bound controls the integral of the sum of absolute
coordinate products, not just the absolute expected total product. -/
theorem crossEnergy_integral_le {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    (∫⁻ z, crossEnergy f g z ∂(predMeasure ℱ μ T)) ≤ ENNReal.ofReal (‖f‖ * ‖g‖) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hholder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  have hnorm := @lp.tsum_mul_le_mul_norm J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) 2 2 hholder f g
  calc
    _ = ∑' j, ∫⁻ z, ‖f j z * g j z‖ₑ ∂(predMeasure ℱ μ T) :=
      lintegral_tsum fun j ↦ ((Lp.aestronglyMeasurable (f j)).mul
        (Lp.aestronglyMeasurable (g j))).enorm
    _ ≤ ∑' j, ENNReal.ofReal (‖f j‖ * ‖g j‖) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hi : Integrable (fun z ↦ f j z * g j z) (predMeasure ℱ μ T) :=
        (Lp.memLp (f j)).integrable_mul (Lp.memLp (g j))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using lp_integral_abs_mul_le (f j) (g j)
    _ = ENNReal.ofReal (∑' j, ‖f j‖ * ‖g j‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        hnorm.1).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hnorm.2

theorem crossEnergy_finite {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), crossEnergy f g z < ∞ :=
  ae_lt_top (crossEnergy_measurable f g)
    ((crossEnergy_integral_le f g).trans_lt ENNReal.ofReal_lt_top).ne

theorem rowCovDensity_norm_le_crossEnergy {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), ‖rowCovDensity f g z‖ ≤ (crossEnergy f g z).toReal := by
  filter_upwards [crossEnergy_finite f g] with z hz
  have hs : Summable fun j ↦ ‖f j z * g j z‖ := by
    simpa only [toReal_enorm] using ENNReal.summable_toReal hz.ne
  change ‖∑' j, f j z * g j z‖ ≤ (∑' j, ‖f j z * g j z‖ₑ).toReal
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ enorm_ne_top)]
  simpa only [toReal_enorm] using norm_tsum_le_tsum_norm hs

theorem integral_abs_rowCovDensity_le {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    (∫ z, |rowCovDensity f g z| ∂(predMeasure ℱ μ T)) ≤ ‖f‖ * ‖g‖ := by
  have hi : Integrable (fun z ↦ (crossEnergy f g z).toReal) (predMeasure ℱ μ T) :=
    integrable_toReal_of_lintegral_ne_top (crossEnergy_measurable f g).aemeasurable
      ((crossEnergy_integral_le f g).trans_lt ENNReal.ofReal_lt_top).ne
  calc
    _ ≤ ∫ z, (crossEnergy f g z).toReal ∂(predMeasure ℱ μ T) :=
      integral_mono_ae (rowCovDensity_integrable f g).abs hi
        (by
          filter_upwards [rowCovDensity_norm_le_crossEnergy f g] with z hz
          simpa only [Real.norm_eq_abs] using hz)
    _ = (∫⁻ z, crossEnergy f g z ∂(predMeasure ℱ μ T)).toReal :=
      integral_toReal (crossEnergy_measurable f g).aemeasurable (crossEnergy_finite f g)
    _ ≤ _ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (crossEnergy_integral_le f g)
      simpa only [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h

end
end MindFormal.GroupsWorld
