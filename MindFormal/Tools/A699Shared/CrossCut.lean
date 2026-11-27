import MindFormal.Tools.A699Shared.UnitEnergy
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem cut_cross_cov_density {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) (s t : ℝ≥0) :
    rowCovDensity (cutRow T s f) (cutRow T t g) =ᵐ[predMeasure ℱ μ T]
      (cutSet (min s t)).indicator (rowCovDensity f g) := by
  classical
  filter_upwards [ae_all_iff.mpr (fun j ↦
      coeFn_indicatorCLM (cutSet s) (measurableSet_cutSet ℱ s) (f j)),
    ae_all_iff.mpr (fun j ↦
      coeFn_indicatorCLM (cutSet t) (measurableSet_cutSet ℱ t) (g j))] with p hs ht
  have he : p ∈ cutSet (Ω := Ω) (min s t) ↔ p ∈ cutSet s ∧ p ∈ cutSet t := by
    simp only [cutSet, mem_prod, mem_Ioc, mem_univ, and_true, le_min_iff]
    tauto
  rw [rowCovDensity]
  by_cases hps : p ∈ cutSet (Ω := Ω) s <;> by_cases hpt : p ∈ cutSet (Ω := Ω) t
  · rw [indicator_of_mem (he.mpr ⟨hps, hpt⟩), rowCovDensity]
    exact tsum_congr fun j ↦ by
      change restrictPred _ _ (f j) p * restrictPred _ _ (g j) p = _
      rw [hs j, ht j, indicator_of_mem hps, indicator_of_mem hpt]
  all_goals
    rw [indicator_of_notMem (by tauto : p ∉ cutSet (Ω := Ω) (min s t))]
    refine (tsum_congr (g := fun _ : J ↦ (0 : ℝ)) ?_).trans tsum_zero
    intro j
    change restrictPred _ _ (f j) p * restrictPred _ _ (g j) p = 0
    rw [hs j, ht j]
    simp [hps, hpt]

/-- Cross-energy of two differently cut original rows is the original
cross-energy at the lesser cut. This retains arbitrary adapted row
directions and is used for joint finite-dimensional characterizations. -/
theorem cut_cross_cov_path {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) (s t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ u,
      rowCovPath (cutRow T s f) (cutRow T t g) u ω =
        rowCovPath f g (min u (min s t)) ω := by
  have hd := (cut_cross_cov_density f g s t).trans
    (rowCovDensity_restrict (cutSet (min s t)) (measurableSet_cutSet ℱ (min s t)) f g).symm
  have he := driftPath_congr_pred T (rowCovDensity_measurable _ _)
    (rowCovDensity_measurable _ _) hd
  have hp := rowCovPath_stopSet f g (isStoppingTime_const ℱ (min s t))
  simp only [← restrictRow_cut_stop] at hp
  filter_upwards [he, hp] with ω heω hpω u
  change driftPath _ T u ω = _
  rw [heω u]
  exact hpω u

theorem constant_cross_path {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) (c : ℝ)
    (hc : rowCovDensity f g =ᵐ[predMeasure ℱ μ T] fun _ ↦ c) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath f g t ω = (min t T : ℝ≥0) * c := by
  have h := driftPath_congr_pred T (rowCovDensity_measurable f g) measurable_const hc
  filter_upwards [h] with ω hω t
  rw [rowCovPath, hω t, driftPath, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc_zero,
    ENNReal.coe_toReal, smul_eq_mul]

end
end MindFormal.A699Shared
