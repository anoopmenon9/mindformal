import MindFormal.Tools.GroupsWorld.WeightedVariation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Continuous weighted cross-variation retains all original loading
correlations. The source rows need no independence from the weights. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem integral_weighted_rowCov_polarization (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) (w : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω) :
    ∀ᵐ ω ∂μ, (∫ s in Ioc 0 T, w s ω * rowCovDensity f g (s, ω) ∂timeMeasure) =
      ((∫ s in Ioc 0 T, w s ω * rowEnergyDensity (f + g) (s, ω) ∂timeMeasure) -
        (∫ s in Ioc 0 T, w s ω * rowEnergyDensity f (s, ω) ∂timeMeasure) -
          ∫ s in Ioc 0 T, w s ω * rowEnergyDensity g (s, ω) ∂timeMeasure) / 2 := by
  have hp : MeasurableSet[ℱ.predictable] {z | rowCovDensity f g z =
      (rowEnergyDensity (f + g) z - rowEnergyDensity f z - rowEnergyDensity g z) / 2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun (rowCovDensity_measurable f g)
      ((((rowEnergyDensity_measurable (f + g)).sub (rowEnergyDensity_measurable f)).sub
        (rowEnergyDensity_measurable g)).div_const 2)
  have hs := ae_ae_of_ae_predMeasure hp (rowCovDensity_polarization f g)
  have hf := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable f)
  have hg := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable g)
  have ha := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable (f + g))
  filter_upwards [hs, hc, hf.prod_left_ae, hg.prod_left_ae, ha.prod_left_ae]
    with ω hsω hcω hfω hgω haω
  change IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure at hfω
  change IntegrableOn (fun s ↦ rowEnergyDensity g (s, ω)) (Ioc 0 T) timeMeasure at hgω
  change IntegrableOn (fun s ↦ rowEnergyDensity (f + g) (s, ω)) (Ioc 0 T) timeMeasure at haω
  have hfi := hfω.continuousOn_mul_of_subset hcω.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hgi := hgω.continuousOn_mul_of_subset hcω.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hai := haω.continuousOn_mul_of_subset hcω.continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  calc
    _ = ∫ s in Ioc 0 T, (w s ω * rowEnergyDensity (f + g) (s, ω) -
        w s ω * rowEnergyDensity f (s, ω) - w s ω * rowEnergyDensity g (s, ω)) / 2
          ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [hsω] with s hs
      rw [hs]
      ring
    _ = _ := by
      have hsub := integral_sub (hai.sub hfi) hgi
      have hsub' := integral_sub hai hfi
      simp only [Pi.sub_apply] at hsub hsub'
      rw [integral_div, hsub, hsub']

def weightedRowCrossSum (X Y w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, w (uniformPartitionTime T n i) ω *
    (X (uniformPartitionTime T n (i + 1)) ω - X (uniformPartitionTime T n i) ω) *
      (Y (uniformPartitionTime T n (i + 1)) ω - Y (uniformPartitionTime T n i) ω)

theorem rowCont_weightedCrossVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) (w : ℝ≥0 → Ω → ℝ)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω) :
    TendstoInMeasure μ (fun n ↦ weightedRowCrossSum (rowCont hB T f) (rowCont hB T g)
      w T (n + 1)) atTop
      (fun ω ↦ ∫ s in Ioc 0 T, w s ω * rowCovDensity f g (s, ω) ∂timeMeasure) := by
  have h := (((rowCont_weightedVariation hB T (f + g) w hw hc).sub_real_noMeas
    (rowCont_weightedVariation hB T f w hw hc)).sub_real_noMeas
      (rowCont_weightedVariation hB T g w hw hc)).const_mul_real_noMeas (1 / 2 : ℝ)
  apply h.congr
  · intro n
    filter_upwards [rowCont_add hB T f g] with ω hω
    simp only [weightedRowQuadraticSum, weightedRowCrossSum, hω,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · filter_upwards [integral_weighted_rowCov_polarization T f g w hc] with ω hω
    rw [hω]
    ring

end
end MindFormal.GroupsWorld
