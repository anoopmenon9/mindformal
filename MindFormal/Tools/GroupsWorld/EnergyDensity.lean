import MindFormal.Tools.GroupsWorld.RowBand
import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false

/-! The predictable sum-square density and its actual continuous integral
on the original ground. Infinite energy exceptional points are harmless
only after proving that they form a null set for the integrand measure. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

def rowEnergyDensity {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (z : ℝ≥0 × Ω) : ℝ :=
  (∑' j, ‖f j z‖ₑ ^ 2).toReal

omit [Countable J] in
theorem rowEnergyDensity_eq {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (z : ℝ≥0 × Ω) :
    rowEnergyDensity f z = ∑' j, (f j z) ^ 2 := by
  rw [rowEnergyDensity, ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness)]
  simp only [ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs]

omit [Countable J] in
theorem rowEnergyDensity_nonneg {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (z) :
    0 ≤ rowEnergyDensity f z := ENNReal.toReal_nonneg

theorem rowEnergyDensity_measurable {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    Measurable[ℱ.predictable] (rowEnergyDensity f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (Measurable.tsum fun j ↦ (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2)
    |>.ennreal_toReal

theorem rowEnergyDensity_finite {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), (∑' j, ‖f j z‖ₑ ^ 2) < ∞ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  apply ae_lt_top (Measurable.tsum fun j ↦
    (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2)
  rw [originalRow_energy]
  exact ENNReal.ofReal_ne_top

theorem rowEnergyDensity_integrable {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    Integrable (rowEnergyDensity f) (predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  apply integrable_toReal_of_lintegral_ne_top
    ((Measurable.tsum fun j ↦
      (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2).aemeasurable)
  rw [originalRow_energy]
  exact ENNReal.ofReal_ne_top

theorem integral_rowEnergyDensity {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    (∫ z, rowEnergyDensity f z ∂(predMeasure ℱ μ T)) = ‖f‖ ^ 2 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change (∫ z, (∑' j, ‖f j z‖ₑ ^ 2).toReal ∂(predMeasure ℱ μ T)) = _
  rw [integral_toReal
    ((Measurable.tsum fun j ↦
      (Lp.stronglyMeasurable (f j)).measurable.enorm.pow_const 2).aemeasurable)
      (rowEnergyDensity_finite f), originalRow_energy,
    ENNReal.toReal_ofReal (sq_nonneg _)]

def rowEnergyPath {T : ℝ≥0} (f : OriginalRow ℱ μ T J) : ℝ≥0 → Ω → ℝ :=
  driftPath (rowEnergyDensity f) T

theorem rowEnergyPath_adapted {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    StronglyAdapted ℱ (rowEnergyPath f) :=
  stronglyAdapted_driftPath (rowEnergyDensity_measurable f).stronglyMeasurable T

theorem rowEnergyPath_continuous [SFinite μ] {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ rowEnergyPath f t ω := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable f)
  filter_upwards [hi.prod_left_ae] with ω hω
  exact continuous_driftPath T hω

theorem rowEnergyPath_integrable [SFinite μ] {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) (t : ℝ≥0) : Integrable (rowEnergyPath f t) μ := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable f)
  have his : Integrable (rowEnergyDensity f)
      ((timeMeasure.restrict (Set.Ioc 0 (min t T))).prod μ) := by
    apply hi.mono_measure
    exact Measure.prod_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl) le_rfl
  exact his.integral_prod_right

theorem integral_rowEnergyPath_terminal [SFinite μ] {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) : (∫ ω, rowEnergyPath f T ω ∂μ) = ‖f‖ ^ 2 := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable f)
  change Integrable (rowEnergyDensity f) ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) at hi
  change (∫ ω, ∫ s in Set.Ioc 0 (min T T), rowEnergyDensity f (s, ω) ∂timeMeasure ∂μ) = _
  rw [min_self, ← integral_prod_symm _ hi,
    integral_trim ℱ.predictable_le_prod (rowEnergyDensity_measurable f).stronglyMeasurable]
  exact integral_rowEnergyDensity f

end
end MindFormal.GroupsWorld
