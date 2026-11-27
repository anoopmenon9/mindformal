import MindFormal.Tools.FellerInvariant
set_option linter.style.header false

/-! Tightness is preserved by probability mixtures and positive Cesàro averages. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem tight_kernel_mixtures {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
    [TopologicalSpace X] [T2Space X] [BorelSpace X]
    (κ : Kernel I X) [IsMarkovKernel κ] (hκ : IsTightMeasureSet (range κ)) :
    IsTightMeasureSet {η : Measure X | ∃ μ : ProbabilityMeasure I, η = κ ∘ₘ μ} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K, hK, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hκ ε hε
  refine ⟨K, hK, ?_⟩
  rintro η ⟨μ, rfl⟩
  rw [Measure.bind_apply hK.measurableSet.compl κ.aemeasurable]
  calc
    ∫⁻ i, κ i Kᶜ ∂(μ : Measure I) ≤ ∫⁻ _ : I, ε ∂(μ : Measure I) :=
      lintegral_mono (fun i ↦ hb _ (mem_range_self i))
    _ = ε := by simp

theorem tight_cesaro {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : ProbabilityMeasure X)
    (ht : IsTightMeasureSet (range (fun n ↦
      (((FellerInvariant.step κ)^[n] μ : ProbabilityMeasure X) : Measure X)))) :
    IsTightMeasureSet {η : Measure X | ∃ n, η = (FellerInvariant.average κ μ n : Measure X)} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K, hK, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨K, hK, ?_⟩
  rintro η ⟨n, rfl⟩
  change (((n + 1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (n + 1),
    (((FellerInvariant.step κ)^[j] μ : ProbabilityMeasure X) : Measure X)) Kᶜ ≤ ε
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  calc
    (n + 1 : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (((FellerInvariant.step κ)^[j] μ : ProbabilityMeasure X) : Measure X) Kᶜ ≤
        (n + 1 : ℝ≥0∞)⁻¹ * ∑ _j ∈ Finset.range (n + 1), ε :=
      mul_le_mul_right (Finset.sum_le_sum (fun j _ ↦ hb _ (mem_range_self j))) _
    _ = ε := by
      simp [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel]

end
end MindFormal.A617Settling
