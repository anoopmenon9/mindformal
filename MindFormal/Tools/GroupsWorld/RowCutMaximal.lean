import MindFormal.Tools.GroupsWorld.TimeCut
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.GroupsWorld.RowEnergy
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Time-resolved maximal estimates retain the total original-source
energy. These are the estimates used by Hilbert–Schmidt Picard iteration. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem restrictPred_sq_energy (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ENNReal.ofReal (‖restrictPred S hS f‖ ^ 2)
      = ∫⁻ z in S, ‖f z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  calc
    _ = ∫⁻ z, ‖restrictPred S hS f z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
      (lintegral_enorm_sq_of_ae_Lp _ (ae_eq_refl _)).symm
    _ = ∫⁻ z, S.indicator (fun z ↦ ‖f z‖ₑ ^ 2) z ∂(predMeasure ℱ μ T) := by
      apply lintegral_congr_ae
      filter_upwards [coeFn_indicatorCLM S hS f] with z hz
      rw [hz]
      by_cases h : z ∈ S <;> simp [h]
    _ = _ := lintegral_indicator hS _

theorem restrictRow_sq_energy [Countable J] (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : OriginalRow ℱ μ T J) :
    ENNReal.ofReal (‖restrictRow T S hS f‖ ^ 2)
      = ∑' j, ∫⁻ z in S, ‖f j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [originalRow_norm_sq,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _)
      (originalRow_summable T (restrictRow T S hS f))]
  exact tsum_congr fun j ↦ restrictPred_sq_energy T S hS (f j)

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem rowSlice_sub (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    rowSlice hB T t (f - g) = rowSlice hB T t f - rowSlice hB T t g := by
  simp only [rowSlice, map_sub]

theorem rowCont_sub (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T f t ω - rowCont hB T g t ω =
      rowCont hB T (f - g) t ω := by
  apply rowCont_unique hB T (f - g)
  · filter_upwards [rowCont_continuous hB T f, rowCont_continuous hB T g]
      with ω hf hg
    exact hf.sub hg
  · intro t
    rw [rowSlice_sub]
    exact ((rowCont_version hB T t f).sub (rowCont_version hB T t g)).trans
      (Lp.coeFn_sub _ _).symm

theorem rowCont_cut_maximal [Countable J] (hB : BrownianFiltration μ ℱ B)
    (T s : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    (∫⁻ ω, (⨆ r ≤ s, ‖rowCont hB T f r ω‖ₑ) ^ 2 ∂μ)
      ≤ 4 * ∑' j, ∫⁻ z in cutSet s, ‖f j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have h := martingale_sup_sq (rowCont_martingale hB T f) (rowCont_continuous hB T f) s
  have he := lintegral_enorm_sq_of_ae_Lp _ (rowCont_timeCut hB T s f)
  rw [(rowIntegral hB T).norm_map, restrictRow_sq_energy] at he
  exact h.trans_eq (congrArg (4 * ·) he)

end
end MindFormal.GroupsWorld
