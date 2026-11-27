import MindFormal.Tools.ScalarExit.SourceVariation
import MindFormal.Tools.ScalarExit.Drift
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian MathFin.AdaptedDrift
open BrownianFiltration

/-- Constant loading scales the weighted quadratic sum by its square. -/
theorem weightedSum_const_mul {Ω : Type*} (X w : ℝ≥0 → Ω → ℝ) (σ : ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    weightedSum (fun t ω ↦ σ*X t ω) w T n ω = σ^2*weightedSum X w T n ω := by
  simp only [weightedSum,← mul_sub,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The scalar source with its constant loading has the expected QV. -/
theorem constant_source_qv (hB : BrownianFiltration μ ℱ B) (j : J)
    (σ : ℝ) (T : ℝ≥0) :
    TendstoInMeasure μ (quadraticSum (fun t ω ↦ σ*B j t ω) T) atTop (fun _ ↦ σ^2*T) := by
  have h := inMeasure_const_mul (fun n ↦ (measurable_quadraticSum (hB.measurable j) T n).aemeasurable)
    (hB.tendstoInMeasure_source_qv j T) (σ^2)
  convert h using 1
  funext n ω
  simp only [quadraticSum,← mul_sub,mul_pow,Finset.mul_sum]

/-- Bounded adapted weights retain the source QV after adding the drift and
constant start. All finite variation and measurability premises are derived. -/
theorem bounded_drift_weighted_qv (hB : BrownianFiltration μ ℱ B) (j : J)
    (b : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ b)
    (hc : ∀ ω, Continuous fun t ↦ b t ω) {C : ℝ} (hb : ∀ t ω, |b t ω| ≤ C)
    (w : ℝ≥0 → Ω → ℝ) (hwa : StronglyAdapted ℱ w)
    (hwc : ∀ ω, Continuous fun t ↦ w t ω) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ t ω, |w t ω| ≤ D) (x₀ σ : ℝ) (T : ℝ≥0) :
    TendstoInMeasure μ (weightedSum (fun t ω ↦ x₀+driftPath b t ω+σ*B j t ω) w T) atTop
      (fun ω ↦ σ^2*(∫ t in Ioc 0 T, w t ω ∂MathFin.ItoIntegralL2.timeMeasure)) := by
  have hA := drift_adapted ℱ b ha hc hb
  have hwm (t) : Measurable (w t) := (hwa t).measurable.mono (ℱ.le t) le_rfl
  have hq := constant_source_qv hB j σ T
  have hW := inMeasure_const_mul (fun n ↦ (weightedSum_measurable _ _
    (hB.measurable j) hwm T n).aemeasurable) (source_weighted_qv hB j w hwa hD hw T hwc) (σ^2)
  have hW' : TendstoInMeasure μ (weightedSum (fun t ω ↦ σ*B j t ω) w T) atTop
      (fun ω ↦ σ^2*(∫ t in Ioc 0 T, w t ω ∂MathFin.ItoIntegralL2.timeMeasure)) := by
    convert hW using 1
    funext n ω
    exact weightedSum_const_mul (B j) w σ T n ω
  have hcA : ∀ ω, Continuous (fun t ↦ x₀+driftPath b t ω) :=
    fun ω ↦ continuous_const.add (continuous_driftPath hc hb ω)
  have hbA : ∀ ω, BoundedVariationOn (fun t ↦ x₀+driftPath b t ω) (Icc 0 T) := by
    intro ω
    exact ((isometry_add_left x₀).lipschitzWith.comp_boundedVariationOn (drift_bv b hc hb T ω))
  have h := weighted_qv_add_bv (fun t ω ↦ σ*B j t ω) (fun t ω ↦ x₀+driftPath b t ω) w T
    (fun t ↦ (hB.measurable j t).const_mul σ)
    (fun t ↦ measurable_const.add ((hA t).measurable.mono (ℱ.le t) le_rfl)) hwm hw
    (.of_forall fun ω ↦ (hcA ω).continuousOn) (.of_forall hbA) hq hW'
  convert h using 1
  congr 1
  funext t ω
  exact add_comm _ _

end
end MindFormal.ScalarExit
