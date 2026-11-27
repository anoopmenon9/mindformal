import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra
import MindFormal.Tools.GroupsWorld.TimeCut
import MindFormal.Tools.ReflectedLocality
set_option linter.style.header false

/-! Predictable restriction and actual stopping of integrated row energies
and covariances. These identities retain the original loading representatives. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

theorem rowEnergyDensity_restrict {T : ℝ≥0} (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : OriginalRow ℱ μ T J) :
    rowEnergyDensity (restrictRow T S hS f) =ᵐ[predMeasure ℱ μ T]
      S.indicator (rowEnergyDensity f) := by
  have ha : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j,
      restrictRow T S hS f j z = S.indicator (fun z ↦ f j z) z :=
    ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM S hS (f j)
  filter_upwards [ha] with z hz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h, rowEnergyDensity_eq, rowEnergyDensity_eq]
    exact tsum_congr fun j ↦ by rw [hz j, indicator_of_mem h]
  · rw [indicator_of_notMem h, rowEnergyDensity_eq]
    simp_rw [hz, indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0), tsum_zero]

theorem rowCovDensity_restrict {T : ℝ≥0} (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f g : OriginalRow ℱ μ T J) :
    rowCovDensity (restrictRow T S hS f) (restrictRow T S hS g) =ᵐ[predMeasure ℱ μ T]
      S.indicator (rowCovDensity f g) := by
  have hf : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j,
      restrictRow T S hS f j z = S.indicator (fun z ↦ f j z) z :=
    ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM S hS (f j)
  have hg : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j,
      restrictRow T S hS g j z = S.indicator (fun z ↦ g j z) z :=
    ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM S hS (g j)
  filter_upwards [hf, hg] with z hfz hgz
  by_cases h : z ∈ S
  · rw [indicator_of_mem h, rowCovDensity, rowCovDensity]
    exact tsum_congr fun j ↦ by rw [hfz j, hgz j, indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, rowCovDensity]
    simp_rw [hfz, indicator_of_notMem h, zero_mul, tsum_zero]

theorem rowEnergyPath_stopSet [SFinite μ] {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t, rowEnergyPath
      (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f) t ω =
        stoppedProcess (rowEnergyPath f) τ t ω := by
  have he := driftPath_congr_pred T
    (rowEnergyDensity_measurable (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f))
    ((rowEnergyDensity_measurable f).indicator (measurableSet_stopSet hτ))
    (rowEnergyDensity_restrict (stopSet τ) (measurableSet_stopSet hτ) f)
  filter_upwards [he] with ω hω t
  exact (hω t).trans (driftPath_stopTime (rowEnergyDensity f) T τ t ω).symm

theorem rowCovPath_stopSet [SFinite μ] {T : ℝ≥0}
    (f g : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath
      (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f)
      (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) g) t ω =
        stoppedProcess (rowCovPath f g) τ t ω := by
  have he := driftPath_congr_pred T
    (rowCovDensity_measurable (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f)
      (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) g))
    ((rowCovDensity_measurable f g).indicator (measurableSet_stopSet hτ))
    (rowCovDensity_restrict (stopSet τ) (measurableSet_stopSet hτ) f g)
  filter_upwards [he] with ω hω t
  exact (hω t).trans (driftPath_stopTime (rowCovDensity f g) T τ t ω).symm

theorem rowEnergyPath_cut [IsProbabilityMeasure μ] {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) (a : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t, rowEnergyPath
      (restrictRow T (cutSet a) (measurableSet_cutSet ℱ a) f) t ω =
        rowEnergyPath f (min t a) ω := by
  rw [restrictRow_cut_stop]
  exact rowEnergyPath_stopSet f (isStoppingTime_const ℱ a)

end
end MindFormal.GroupsWorld
