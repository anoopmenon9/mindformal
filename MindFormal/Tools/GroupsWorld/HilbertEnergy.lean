import MindFormal.Tools.GroupsWorld.HilbertCoefficients
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The sum of the energies of every original loading row is exactly the
integral of the full Hilbert–Schmidt norm. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

theorem hilbertLoading_rows_cut_energy
    (a : ℝ≥0 × Ω → HilbertLoading I J)
    (hp : StronglyMeasurable[ℱ.predictable] a) (ha : MemLp a 2 (predMeasure ℱ μ T))
    (s : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖hilbertLoading_rows a hp ha i j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) =
      ∫⁻ z in cutSet s, ‖a z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  calc
    _ = ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖a z i j‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro j
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (hilbertLoading_rows_ae a hp ha)] with z hz
      rw [hz i j]
    _ = ∫⁻ z in cutSet s, ∑ i, ∑' j, ‖a z i j‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      symm
      rw [lintegral_finsetSum']
      · apply Finset.sum_congr rfl
        intro i _
        exact lintegral_tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            hp).enorm.pow_const 2).aemeasurable
      · intro i _
        exact .tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            hp).enorm.pow_const 2).aemeasurable
    _ = _ := lintegral_congr fun z ↦ (hilbertLoading_enorm_sq (a z)).symm

namespace HSLipschitzCoeff

theorem cut_amp_energy [IsFiniteMeasure μ] (c : HSLipschitzCoeff ℱ I J)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖c.ampRows X i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) =
      ∫⁻ z in cutSet s, ‖c.amp z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
  hilbertLoading_rows_cut_energy _ _ _ s

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
