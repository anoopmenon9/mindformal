import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Stopped original-source isometry uniqueness. A continuous original row
integral of finite variation has every source loading zero. -/
theorem row_zero_of_boundedVariation (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (f : OriginalRow ℱ μ H J)
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ rowCont hB H f t ω) (Icc 0 H)) :
    f = 0 := by
  have hq0 : TendstoInMeasure μ (BrownianFiltration.quadraticSum (rowCont hB H f) H)
      atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) ?_
    · exact (BrownianFiltration.measurable_quadraticSum
        (fun t ↦ (rowCont_adapted hB H f t).measurable.mono (ℱ.le t) le_rfl)
        H k).aestronglyMeasurable
    · filter_upwards [rowCont_continuous hB H f, hv] with ω hc hv
      simpa only [BrownianFiltration.quadraticSum] using
        tendsto_qv_zero_of_continuous_bv H (fun t ↦ rowCont hB H f t ω) hc.continuousOn hv
  have he := tendstoInMeasure_ae_unique (rowCont_quadraticSum_tendsto hB H f H) hq0
  have hn : ‖f‖ ^ 2 = 0 := calc
    ‖f‖ ^ 2 = ∫ ω, rowEnergyPath f H ω ∂μ := (integral_rowEnergyPath_terminal f).symm
    _ = 0 := by rw [integral_congr_ae he, integral_zero]
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)

end
end MindFormal.CountableScopeRepair
