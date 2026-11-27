import MindFormal.Tools.GroupsWorld.HilbertLoading
import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A predictable Hilbert–Schmidt loading in L² gives all original rows
on the same ground. Its total energy is the Hilbert–Schmidt norm. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

omit [Countable J] in
theorem hilbertLoading_rowEnergy {a : ℝ≥0 × Ω → HilbertLoading I J}
    (ha : MemLp a 2 (predMeasure ℱ μ T)) (i : I) :
    (∫⁻ z, ∑' j, ‖a z i j‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞ :=
  (lintegral_mono fun z ↦ hilbertLoading_row_enorm_sq_le (a z) i).trans_lt
    (lintegral_sq_lt_top ha)

def hilbertLoading_rows (a : ℝ≥0 × Ω → HilbertLoading I J)
    (hp : StronglyMeasurable[ℱ.predictable] a) (ha : MemLp a 2 (predMeasure ℱ μ T))
    (i : I) : OriginalRow ℱ μ T J :=
  rowFromEnergy T (fun j z ↦ a z i j)
    (fun j ↦ ((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
      hp).aestronglyMeasurable)
    (hilbertLoading_rowEnergy ha i)

theorem hilbertLoading_rows_ae (a : ℝ≥0 × Ω → HilbertLoading I J)
    (hp : StronglyMeasurable[ℱ.predictable] a) (ha : MemLp a 2 (predMeasure ℱ μ T)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ i j, hilbertLoading_rows a hp ha i j z = a z i j :=
  ae_all_iff.mpr fun i ↦ rowFromEnergy_ae T (fun j z ↦ a z i j) _ _

theorem hilbertLoading_rows_cut_sub_energy
    (a b : ℝ≥0 × Ω → HilbertLoading I J)
    (hp : StronglyMeasurable[ℱ.predictable] a) (hq : StronglyMeasurable[ℱ.predictable] b)
    (ha : MemLp a 2 (predMeasure ℱ μ T)) (hb : MemLp b 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet s,
      ‖(hilbertLoading_rows a hp ha i - hilbertLoading_rows b hq hb i) j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T)) =
      ∫⁻ z in cutSet s, ‖a z - b z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have he (i : I) (j : J) :
      (fun z ↦ (hilbertLoading_rows a hp ha i - hilbertLoading_rows b hq hb i) j z)
        =ᵐ[predMeasure ℱ μ T] fun z ↦ a z i j - b z i j := by
    filter_upwards [hilbertLoading_rows_ae a hp ha, hilbertLoading_rows_ae b hq hb,
      Lp.coeFn_sub (hilbertLoading_rows a hp ha i j) (hilbertLoading_rows b hq hb i j)]
      with z h1 h2 h3
    exact h3.trans (congrArg₂ (· - ·) (h1 i j) (h2 i j))
  calc
    _ = ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖a z i j - b z i j‖ₑ ^ 2
        ∂(predMeasure ℱ μ T) := by
      apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro j
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (he i j)] with z hz
      rw [hz]
    _ = ∫⁻ z in cutSet s, ∑ i, ∑' j, ‖a z i j - b z i j‖ₑ ^ 2
        ∂(predMeasure ℱ μ T) := by
      symm
      rw [lintegral_finsetSum']
      · apply Finset.sum_congr rfl
        intro i _
        exact lintegral_tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            (hp.sub hq)).enorm.pow_const 2).aemeasurable
      · intro i _
        exact .tsum fun j ↦
          (((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
            (hp.sub hq)).enorm.pow_const 2).aemeasurable
    _ = _ := lintegral_congr fun z ↦ (hilbertLoading_enorm_sq (a z - b z)).symm

end
end MindFormal.GroupsWorld
