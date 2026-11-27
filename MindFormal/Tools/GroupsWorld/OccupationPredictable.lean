import MindFormal.Tools.GroupsWorld.OccupationAgreement
import MindFormal.Tools.PredictableAgreement
set_option linter.style.header false

/-! Occupation-stop agreement holds for the predictable integrand measure.
Only the equations use predictable receipt versions; raw point values do not change. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

theorem ae_predMeasure_of_pathwise_ae {H : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (hP : MeasurableSet[ℱ.predictable] {z | P z})
    (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 H → P (s, ω)) :
    ∀ᵐ z ∂(predMeasure ℱ μ H), P z := by
  let S : Set (ℝ≥0 × Ω) := Ioc 0 H ×ˢ univ
  have hS : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 H MeasurableSet.univ
  have hQ : MeasurableSet[ℱ.predictable] {z | z ∈ S → P z} := by
    have he : {z | z ∈ S → P z} = Sᶜ ∪ {z | P z} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [he]
    exact hS.compl.union hP
  have hq := ae_predMeasure_of_ae_ae (T := H) hQ (by
    filter_upwards [h] with ω hω
    filter_upwards [hω] with s hs hS
    exact hs hS.1)
  have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ H), z ∈ S := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem hS
  filter_upwards [hq, hsupp] with z hz hs using hz hs

theorem ae_capped_predVersion_eq_predMeasure [ℱ.IsRightContinuous]
    {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u)
    {U V : ℝ≥0} (hUV : U ≤ V) (H : ℝ≥0) :
    ∀ᵐ z ∂(predMeasure ℱ μ H), z ∈ stopSet (occupationStop u U) →
      boundedPredVersion U (fun t ω ↦ clampBox U (u t ω)) z =
        boundedPredVersion V (fun t ω ↦ clampBox V (u t ω)) z := by
  have hsm (R : ℝ≥0) : StronglyMeasurable[ℱ.predictable]
      (boundedPredVersion R (fun t ω ↦ clampBox R (u t ω))) :=
    stronglyMeasurable_boundedPredVersion (progressive_clampBox hu R) R
      (fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem R _))
      (measurable_progressive_path (progressive_clampBox hu R))
  apply ae_predMeasure_of_pathwise_ae
  · have hstop := measurableSet_stopSet (isStoppingTime_occupationStop hu U)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have he : {z | z ∈ stopSet (occupationStop u U) →
        boundedPredVersion U (fun t ω ↦ clampBox U (u t ω)) z =
          boundedPredVersion V (fun t ω ↦ clampBox V (u t ω)) z} =
      (stopSet (occupationStop u U))ᶜ ∪
      {z | boundedPredVersion U (fun t ω ↦ clampBox U (u t ω)) z =
        boundedPredVersion V (fun t ω ↦ clampBox V (u t ω)) z} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [he]
    exact hstop.compl.union ((hsm U).measurableSet_eq_fun (hsm V))
  · exact .of_forall fun ω ↦ ae_capped_predVersion_eq_on_occupationStop hu hUV H ω

end
end MindFormal.GroupsWorld
