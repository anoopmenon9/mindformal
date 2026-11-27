import MindFormal.Tools.GroupsWorld.RowEnergy
set_option linter.style.header false

/-! Finite expected total energy supplies the row-space membership used
by the original countable-source integral. No finite support is required. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem memLp_of_rowEnergy (T : ℝ≥0) (σ : J → ℝ≥0 × Ω → ℝ)
    (hp : ∀ j, AEStronglyMeasurable[ℱ.predictable] (σ j) (predMeasure ℱ μ T))
    (hE : (∫⁻ z, ∑' j, ‖σ j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞) (j : J) :
    MemLp (σ j) 2 (predMeasure ℱ μ T) := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hp j)).mpr
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    (lintegral_mono fun z ↦ ENNReal.le_tsum j).trans_lt hE

theorem summable_of_rowEnergy [Countable J] (T : ℝ≥0)
    (σ : J → ℝ≥0 × Ω → ℝ) (hσ : ∀ j, MemLp (σ j) 2 (predMeasure ℱ μ T))
    (hE : (∫⁻ z, ∑' j, ‖σ j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞) :
    Summable fun j ↦ ‖(hσ j).toLp (σ j)‖ ^ 2 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [lintegral_tsum (fun j ↦ (hσ j).aestronglyMeasurable.enorm.pow_const 2)] at hE
  have hi (j : J) : (∫⁻ z, ‖σ j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) =
      ENNReal.ofReal (‖(hσ j).toLp (σ j)‖ ^ 2) :=
    lintegral_enorm_sq_of_ae_Lp _ (hσ j).coeFn_toLp.symm
  simp_rw [hi] at hE
  have hs := ENNReal.summable_toReal hE.ne
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

/-- A row is constructed from a predictable loading and its finite
expected total square energy. These are properties of primitive data. -/
def rowFromEnergy [Countable J] (T : ℝ≥0) (σ : J → ℝ≥0 × Ω → ℝ)
    (hp : ∀ j, AEStronglyMeasurable[ℱ.predictable] (σ j) (predMeasure ℱ μ T))
    (hE : (∫⁻ z, ∑' j, ‖σ j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞) :
    OriginalRow ℱ μ T J :=
  rowOfMemLp T σ (memLp_of_rowEnergy T σ hp hE)
    (summable_of_rowEnergy T σ (memLp_of_rowEnergy T σ hp hE) hE)

theorem rowFromEnergy_ae [Countable J] (T : ℝ≥0) (σ : J → ℝ≥0 × Ω → ℝ)
    (hp : ∀ j, AEStronglyMeasurable[ℱ.predictable] (σ j) (predMeasure ℱ μ T))
    (hE : (∫⁻ z, ∑' j, ‖σ j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ j, rowFromEnergy T σ hp hE j z = σ j z :=
  ae_all_iff.mpr fun j ↦ (memLp_of_rowEnergy T σ hp hE j).coeFn_toLp

end
end MindFormal.GroupsWorld
