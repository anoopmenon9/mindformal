import MindFormal.Tools.GroupsWorld.HilbertPredictable
import MindFormal.Tools.GroupsWorld.RowCutMaximal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Restricting a difference of complete loading rows preserves the
Hilbert–Schmidt energy identity on the same predictable set. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

theorem hilbertLoading_restricted_sub_energy
    (a b : ℝ≥0 × Ω → HilbertLoading I J)
    (hp : StronglyMeasurable[ℱ.predictable] a) (hq : StronglyMeasurable[ℱ.predictable] b)
    (ha : MemLp a 2 (predMeasure ℱ μ T)) (hb : MemLp b 2 (predMeasure ℱ μ T))
    (S : Set (ℝ≥0 × Ω)) (hS : MeasurableSet[ℱ.predictable] S) (u : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet u,
      ‖restrictRow T S hS (hilbertLoading_rows a hp ha i
        - hilbertLoading_rows b hq hb i) j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      = ∫⁻ z in cutSet u, ‖S.indicator (fun z ↦ a z - b z) z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let d := S.indicator (fun z ↦ a z - b z)
  have hd : StronglyMeasurable d := (hp.sub hq).indicator hS
  have he (i : I) (j : J) :
      (fun z ↦ restrictRow T S hS (hilbertLoading_rows a hp ha i
        - hilbertLoading_rows b hq hb i) j z)
        =ᵐ[predMeasure ℱ μ T] fun z ↦ d z i j := by
    filter_upwards [hilbertLoading_rows_ae a hp ha, hilbertLoading_rows_ae b hq hb,
      Lp.coeFn_sub (hilbertLoading_rows a hp ha i j) (hilbertLoading_rows b hq hb i j),
      coeFn_indicatorCLM S hS
        ((hilbertLoading_rows a hp ha i - hilbertLoading_rows b hq hb i) j)]
      with z h1 h2 h3 h4
    change restrictPred S hS _ z = _
    rw [h4]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact h3.trans ((congrArg₂ (· - ·) (h1 i j) (h2 i j)).trans (by
        simp only [d, indicator_of_mem hz]
        rfl))
    · simp only [d, indicator_of_notMem hz]
      rfl
  calc
    _ = ∑ i, ∑' j, ∫⁻ z in cutSet u, ‖d z i j‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro j
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (he i j)] with z hz
      rw [hz]
    _ = ∫⁻ z in cutSet u, ∑ i, ∑' j, ‖d z i j‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
      symm
      rw [lintegral_finsetSum']
      · apply Finset.sum_congr rfl
        intro i _
        exact lintegral_tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            hd).enorm.pow_const 2).aemeasurable
      · intro i _
        exact .tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            hd).enorm.pow_const 2).aemeasurable
    _ = _ := lintegral_congr fun z ↦ (hilbertLoading_enorm_sq (d z)).symm

end
end MindFormal.GroupsWorld
