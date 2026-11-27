import MindFormal.Tools.A699Shared.ScalarOriginalIto
import MindFormal.Tools.GroupsWorld.RowHorizon
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- Restricting an original row commutes with a predictable scalar weight
which agrees up to the smaller horizon. This is an equality of the original
L2 integrands, so subsequent integrals keep the same Brownian sources. -/
theorem horizon_rowWeight_eq {S T : ℝ≥0} (hST : S ≤ T)
    (w v : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    (hv : IsStronglyPredictable ℱ v) {C D : ℝ}
    (hC : ∀ s ω, |w s ω| ≤ C) (hD : ∀ s ω, |v s ω| ≤ D)
    (r : OriginalRow ℱ μ T J) (he : ∀ s ≤ S, ∀ ω, v s ω = w s ω) :
    rowWeight S v hv hD (horizonRow hST r) =
      horizonRow hST (rowWeight T w hw hC r) := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [coeFn_mulWeight S v hv hD (horizonRow hST r j),
    horizonRestrict_ae hST (r j),
    horizonRestrict_ae hST (rowWeight T w hw hC r j),
    ae_mono (predMeasure_mono hST) (coeFn_mulWeight T w hw hC (r j)),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z h1 h2 h3 h4 hz
  change rowWeight S v hv hD (horizonRow hST r) j z = _ at h1
  change horizonRow hST (rowWeight T w hw hC r) j z = _ at h3
  change rowWeight T w hw hC r j z = _ at h4
  rw [h1, h3, h4, he z.1 hz.1.2 z.2]
  change w z.1 z.2 * horizonRestrict hST (r j) z = _
  rw [h2]

theorem horizon_rowEnergy [Countable J] {S T : ℝ≥0} (hST : S ≤ T)
    (r : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂predMeasure ℱ μ S,
      rowEnergyDensity (horizonRow hST r) z = rowEnergyDensity r z := by
  filter_upwards [ae_all_iff.mpr (fun j : J ↦ horizonRestrict_ae hST (r j))] with z hz
  rw [rowEnergyDensity_eq, rowEnergyDensity_eq]
  apply tsum_congr
  intro j
  change horizonRestrict hST (r j) z ^ 2 = r j z ^ 2
  rw [hz j]

theorem horizon_rowEnergy_sections [Countable J] {S T : ℝ≥0} (hST : S ≤ T)
    (r : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 S),
      rowEnergyDensity (horizonRow hST r) (s, ω) = rowEnergyDensity r (s, ω) :=
  ae_ae_of_ae_predMeasure (measurableSet_eq_fun
    (rowEnergyDensity_measurable (horizonRow hST r)) (rowEnergyDensity_measurable r))
    (horizon_rowEnergy hST r)

end
end MindFormal.A699Shared
