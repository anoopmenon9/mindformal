import MindFormal.Tools.A699Shared.GaussianRows
import MindFormal.Tools.GroupsWorld.EnergyRestriction
import MindFormal.Tools.GroupsWorld.StochasticMean
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

def cutRow (T s : ℝ≥0) (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  restrictRow T (cutSet s) (measurableSet_cutSet ℱ s) f

omit [IsProbabilityMeasure μ] in
theorem unit_row_bound {T : ℝ≥0} (f : OriginalRow ℱ μ T J)
    (hf : rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ 1 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  filter_upwards [hf] with p hp
  change rowEnergyDensity f p = 1 at hp
  rw [rowEnergyDensity_eq, tsum_fintype] at hp
  have hs : (f j p) ^ 2 ≤ ∑ k, (f k p) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (f k p)) (Finset.mem_univ j)
  rw [hp] at hs
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hs)

omit [Finite J] [IsProbabilityMeasure μ] in
theorem cutRow_bound {T : ℝ≥0} (f : OriginalRow ℱ μ T J) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) (s : ℝ≥0) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |cutRow T s f j p| ≤ K := by
  filter_upwards [hf j, coeFn_indicatorCLM (cutSet s) (measurableSet_cutSet ℱ s) (f j)]
    with p hp he
  change |restrictPred (cutSet s) _ (f j) p| ≤ K
  rw [he]
  by_cases hs : p ∈ cutSet (Ω := Ω) s
  · rwa [indicator_of_mem hs]
  · simpa only [indicator_of_notMem hs, abs_zero] using hK

theorem unit_energy_path {T : ℝ≥0} (f : OriginalRow ℱ μ T J)
    (hf : rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1) :
    ∀ᵐ ω ∂μ, ∀ t, rowEnergyPath f t ω = (min t T : ℝ≥0) := by
  have h := driftPath_congr_pred T (rowEnergyDensity_measurable f) measurable_const hf
  filter_upwards [h] with ω hω t
  rw [rowEnergyPath, hω t, driftPath, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc_zero,
    ENNReal.coe_toReal, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure μ] in
theorem cut_cross_density {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (s t : ℝ≥0) :
    rowCovDensity (cutRow T s f) (cutRow T t f) =ᵐ[predMeasure ℱ μ T]
      rowEnergyDensity (cutRow T (min s t) f) := by
  classical
  filter_upwards [ae_all_iff.mpr (fun j ↦
      coeFn_indicatorCLM (cutSet s) (measurableSet_cutSet ℱ s) (f j)),
    ae_all_iff.mpr (fun j ↦
      coeFn_indicatorCLM (cutSet t) (measurableSet_cutSet ℱ t) (f j)),
    ae_all_iff.mpr (fun j ↦
      coeFn_indicatorCLM (cutSet (min s t)) (measurableSet_cutSet ℱ (min s t)) (f j))]
    with p hs ht hm
  rw [rowCovDensity, rowEnergyDensity_eq]
  apply tsum_congr
  intro j
  change restrictPred (cutSet s) _ (f j) p * restrictPred (cutSet t) _ (f j) p =
    (restrictPred (cutSet (min s t)) _ (f j) p) ^ 2
  rw [hs j, ht j, hm j]
  have he : p ∈ cutSet (Ω := Ω) (min s t) ↔ p ∈ cutSet s ∧ p ∈ cutSet t := by
    simp only [cutSet, mem_prod, mem_Ioc, mem_univ, and_true, le_min_iff]
    tauto
  by_cases hps : p ∈ cutSet (Ω := Ω) s <;>
    by_cases hpt : p ∈ cutSet (Ω := Ω) t <;>
    simp only [indicator_apply, hps, hpt, he, and_self, false_and,
      and_false, ite_true, ite_false, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), sq]

theorem unit_cut_cross {T : ℝ≥0} (f : OriginalRow ℱ μ T J)
    (hf : rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    rowCovPath (cutRow T s f) (cutRow T t f) T =ᵐ[μ] fun _ ↦ (min s t : ℝ≥0) := by
  have hd := driftPath_congr_pred T (rowCovDensity_measurable (cutRow T s f) (cutRow T t f))
    (rowEnergyDensity_measurable (cutRow T (min s t) f)) (cut_cross_density f s t)
  filter_upwards [hd, rowEnergyPath_cut f (min s t), unit_energy_path f hf]
    with ω hdω hcω heω
  change driftPath _ T T ω = _
  rw [hdω T, ← rowEnergyPath, cutRow, hcω T, heω (min T (min s t)),
    min_eq_right ((min_le_left s t).trans hs), min_eq_left ((min_le_right s t).trans ht)]

end
end MindFormal.A699Shared
