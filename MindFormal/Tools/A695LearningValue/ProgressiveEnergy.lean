import MindFormal.Tools.A617Settling.ProgressiveChange

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Settling GroupsWorld ItoFiltration Filter
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Predictable replacement preserves the actual time energy of a bounded
progressive original-source control, on every path outside one null set. -/
theorem progressive_energy {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, rowEnergyPath
      (finiteRow T (progressiveLp (μ := μ) hu U hU T)) T ω =
        ∫ t in Ioc 0 T, (∑ j, (u t ω j)^2) ∂timeMeasure := by
  let β : ℝ≥0 × Ω → ℝ := fun p ↦ ∑ j, (boundedPredVersion U u p j)^2
  have hm j := (continuous_apply j).comp_stronglyMeasurable
    (stronglyMeasurable_boundedPredVersion hu U hU (measurable_progressive_path hu))
  have hβ : Measurable[ℱ.predictable] β := by
    exact Finset.measurable_sum _ (fun j _ ↦ (hm j).measurable.pow_const 2)
  have he : rowEnergyDensity (finiteRow T (progressiveLp (μ := μ) hu U hU T))
      =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr (fun j ↦
      (progressiveCoordinate_memLp (μ := μ) hu U hU T j).coeFn_toLp)] with p hp
    rw [rowEnergyDensity_eq,tsum_fintype]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg (·^2) (hp j))
  have hd := driftPath_congr_pred T (rowEnergyDensity_measurable _) hβ he
  filter_upwards [hd] with ω hω
  change driftPath _ T T ω = _
  rw [hω]
  change (∫ t in Ioc 0 (min T T), β (t,ω) ∂timeMeasure) = _
  rw [min_self]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (ae_boundedPredVersion_eq hU (measurable_progressive_path hu) ω)] with t ht
  dsimp only [β]
  rw [ht]

/-- A deterministic time support gives a uniform energy price. In the
spacing application it is the union of the moved presentation windows. -/
theorem progressive_energy_support {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0)
    (D : Set ℝ≥0) (hD : MeasurableSet D) (hzero : ∀ t ∉ D, ∀ ω, u t ω = 0) :
    ∀ᵐ ω ∂μ, rowEnergyPath
      (finiteRow T (progressiveLp (μ := μ) hu U hU T)) T ω ≤
        (Fintype.card J : ℝ)*U^2*timeMeasure.real (D ∩ Ioc 0 T) := by
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ,timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top⟩
  filter_upwards [progressive_energy (μ := μ) hu U hU T] with ω hω
  rw [hω]
  let f : ℝ≥0 → ℝ := D.indicator (fun _ ↦ (Fintype.card J : ℝ)*U^2)
  have hi : Integrable f (timeMeasure.restrict (Ioc 0 T)) :=
    (integrable_const _).indicator hD
  have hb (t : ℝ≥0) : (∑ j, (u t ω j)^2) ≤ f t := by
    by_cases ht : t ∈ D
    · rw [show f t = (Fintype.card J : ℝ)*U^2 from indicator_of_mem ht _]
      calc
        _ ≤ ∑ _j : J, (U : ℝ)^2 := by
          apply Finset.sum_le_sum
          intro j _
          have hj := (norm_le_pi_norm (u t ω) j).trans (hU t ω)
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg (u t ω j)) U.coe_nonneg).mpr hj
        _ = _ := by simp
    · rw [show f t = 0 from indicator_of_notMem ht _,hzero t ht ω]
      simp
  calc
    _ ≤ ∫ t in Ioc 0 T, f t ∂timeMeasure :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi (Eventually.of_forall hb)
    _ = _ := by
      rw [integral_indicator hD]
      simp only [integral_const,smul_eq_mul,Measure.restrict_restrict hD,
        measureReal_def,Measure.restrict_apply_univ]
      rw [inter_comm D (Ioc 0 T)]
      ring

end
end MindFormal.A695LearningValue
