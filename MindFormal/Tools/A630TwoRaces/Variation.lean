import MindFormal.Tools.GroupsWorld.SemimartingaleVariation
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Finite J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A pathwise implication on a single full-measure set. In particular no
conditioning of the Brownian filtration on a future flat-path event occurs. -/
theorem row_bv_loading_zero (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (f : OriginalRow ℱ μ H J) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ rowCont hB H f t ω) (Icc 0 H) →
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, f j (t, ω) = 0 := by
  let _ := Fintype.ofFinite J
  obtain ⟨ns, hns, hlim⟩ := (rowCont_quadraticSum_tendsto hB H f H).exists_seq_tendsto_ae
  have hint := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable f)
  filter_upwards [hlim, rowCont_continuous hB H f, hint.prod_left_ae] with ω hlim hc hi hv
  have hz := (tendsto_qv_zero_of_continuous_bv H
    (fun t ↦ rowCont hB H f t ω) hc.continuousOn hv).comp hns.tendsto_atTop
  have he := tendsto_nhds_unique hlim hz
  change (∫ t in Ioc 0 (min H H), rowEnergyDensity f (t, ω)
    ∂MathFin.ItoIntegralL2.timeMeasure) = 0 at he
  rw [min_self] at he
  have hd := (integral_eq_zero_iff_of_nonneg
    (fun t ↦ rowEnergyDensity_nonneg f (t, ω)) hi).mp he
  filter_upwards [hd] with t ht j
  rw [rowEnergyDensity_eq, tsum_fintype] at ht
  change (∑ k, (f k (t, ω)) ^ 2) = 0 at ht
  have hj := Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ (f k (t, ω)) ^ 2)
    (fun k _ ↦ sq_nonneg (f k (t, ω))) (Finset.mem_univ j)
  nlinarith [sq_nonneg (f j (t, ω))]

end
end MindFormal.A630TwoRaces
