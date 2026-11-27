import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra
set_option linter.style.header false

/-! The integrated square-energy is continuous from the full Hilbert row
space to L¹, uniformly over the observation time in the fixed window. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

theorem rowEnergyDensity_sub {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    (fun z ↦ rowEnergyDensity f z - rowEnergyDensity g z) =ᵐ[predMeasure ℱ μ T]
      rowCovDensity (f - g) (f + g) := by
  have hm : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j, (f - g) j z = f j z - g j z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (f j) (g j)
  have hp : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j, (f + g) j z = f j z + g j z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_add (f j) (g j)
  filter_upwards [hm, hp, rowEnergyDensity_summable f, rowEnergyDensity_summable g]
    with z hmz hpz hf hg
  rw [rowEnergyDensity_eq, rowEnergyDensity_eq, ← hf.tsum_sub hg, rowCovDensity]
  exact tsum_congr fun j ↦ by rw [hmz j, hpz j]; ring

theorem integral_abs_rowEnergyDensity_sub_le {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    (∫ z, |rowEnergyDensity f z - rowEnergyDensity g z| ∂predMeasure ℱ μ T) ≤
      ‖f - g‖ * ‖f + g‖ := by
  calc
    _ = ∫ z, |rowCovDensity (f - g) (f + g) z| ∂predMeasure ℱ μ T := by
      apply integral_congr_ae
      filter_upwards [rowEnergyDensity_sub f g] with z hz
      rw [hz]
    _ ≤ _ := integral_abs_rowCovDensity_le _ _

theorem rowEnergyPath_L1_stability [SFinite μ] {T : ℝ≥0}
    (f g : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    (∫ ω, |rowEnergyPath f t ω - rowEnergyPath g t ω| ∂μ) ≤ ‖f - g‖ * ‖f + g‖ := by
  let β : ℝ≥0 × Ω → ℝ := fun z ↦ |rowEnergyDensity f z - rowEnergyDensity g z|
  have hβ : StronglyMeasurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((rowEnergyDensity_measurable f).sub
      (rowEnergyDensity_measurable g)).abs.stronglyMeasurable
  have hi := ((rowEnergyDensity_integrable f).sub (rowEnergyDensity_integrable g)).abs
  have hip := integrable_of_integrable_trim ℱ.predictable_le_prod hi
  have hfp := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable f)
  have hgp := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable g)
  change Integrable β ((timeMeasure.restrict (Ioc 0 T)).prod μ) at hip
  have hbound : ∀ᵐ ω ∂μ, |rowEnergyPath f t ω - rowEnergyPath g t ω| ≤
      ∫ s in Ioc 0 T, β (s, ω) ∂timeMeasure := by
    filter_upwards [hfp.prod_left_ae, hgp.prod_left_ae, hip.prod_left_ae]
      with ω hf hg hb
    change IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure at hf
    change IntegrableOn (fun s ↦ rowEnergyDensity g (s, ω)) (Ioc 0 T) timeMeasure at hg
    change IntegrableOn (fun s ↦ β (s, ω)) (Ioc 0 T) timeMeasure at hb
    have hset : Ioc (0 : ℝ≥0) (min t T) ⊆ Ioc 0 T :=
      Ioc_subset_Ioc_right (min_le_right t T)
    change |(∫ s in Ioc 0 (min t T), rowEnergyDensity f (s, ω) ∂timeMeasure) -
      (∫ s in Ioc 0 (min t T), rowEnergyDensity g (s, ω) ∂timeMeasure)| ≤ _
    rw [← integral_sub (hf.mono_set hset) (hg.mono_set hset)]
    calc
      _ ≤ ∫ s in Ioc 0 (min t T), β (s, ω) ∂timeMeasure := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s ↦ rowEnergyDensity f (s, ω) - rowEnergyDensity g (s, ω))
      _ ≤ _ := setIntegral_mono_set hb (.of_forall fun s ↦ abs_nonneg _)
        (.of_forall fun _ hs ↦ hset hs)
  calc
    _ ≤ ∫ ω, ∫ s in Ioc 0 T, β (s, ω) ∂timeMeasure ∂μ :=
      integral_mono_ae ((rowEnergyPath_integrable f t).sub
        (rowEnergyPath_integrable g t)).abs hip.integral_prod_right hbound
    _ = ∫ z, β z ∂predMeasure ℱ μ T := by
      rw [← integral_prod_symm _ hip]
      exact integral_trim ℱ.predictable_le_prod hβ
    _ ≤ _ := integral_abs_rowEnergyDensity_sub_le f g

end
end MindFormal.GroupsWorld
