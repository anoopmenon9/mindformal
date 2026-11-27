import MindFormal.Tools.GroupsWorld.RowHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Every time slice is the original L² row integral of the loading cut
at that time, on its original predictable measure and common filtration. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem restrictRow_cut_stop (T s : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    restrictRow T (cutSet s) (measurableSet_cutSet ℱ s) f =
      restrictRow T (stopSet (fun _ : Ω ↦ (s : WithTop ℝ≥0)))
        (measurableSet_stopSet (isStoppingTime_const ℱ s)) f := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM (cutSet s) (measurableSet_cutSet ℱ s) (f j),
    coeFn_indicatorCLM (stopSet (fun _ : Ω ↦ (s : WithTop ℝ≥0)))
      (measurableSet_stopSet (isStoppingTime_const ℱ s)) (f j),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) T] with z hcut hstop hz
  change restrictPred (cutSet s) _ (f j) z = restrictPred (stopSet _) _ (f j) z
  rw [hcut, hstop]
  have heq : z ∈ cutSet (Ω := Ω) s ↔ z ∈ stopSet (fun _ : Ω ↦ (s : WithTop ℝ≥0)) := by
    simp only [cutSet, stopSet, mem_prod, mem_Ioc, mem_univ, and_true, mem_ofPred_eq,
      WithTop.coe_le_coe, hz.1.1, true_and]
  by_cases hzs : z ∈ cutSet (Ω := Ω) s
  · rw [indicator_of_mem hzs, indicator_of_mem (heq.mp hzs)]
  · rw [indicator_of_notMem hzs, indicator_of_notMem (fun h ↦ hzs (heq.mpr h))]

theorem rowIntegral_timeCut [Countable J] (hB : BrownianFiltration μ ℱ B)
    (T s : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    rowIntegral hB T (restrictRow T (cutSet s) (measurableSet_cutSet ℱ s) f)
      = rowSlice hB T s f := by
  rw [restrictRow_cut_stop]
  apply Lp.ext
  have hs := rowCont_stopSet_at hB T f (isStoppingTime_const ℱ s) T
  have heq : stoppedProcess (rowCont hB T f) (fun _ : Ω ↦ (s : WithTop ℝ≥0)) T
      = rowCont hB T f s := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    change rowCont hB T f (min T s) ω = rowCont hB T f s ω
    rw [min_comm T s, rowCont_min]
  rw [heq] at hs
  exact (rowCont_terminal hB T _).symm.trans (hs.trans (rowCont_version hB T s f))

/-- Identification with the original stopped row integral at each time. -/
theorem rowCont_timeCut [Countable J] (hB : BrownianFiltration μ ℱ B)
    (T t : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    rowCont hB T f t =ᵐ[μ]
      ⇑(rowIntegral hB T (restrictRow T (cutSet t) (measurableSet_cutSet ℱ t) f)) := by
  rw [rowIntegral_timeCut hB]
  exact rowCont_version hB T t f

end
end MindFormal.GroupsWorld
