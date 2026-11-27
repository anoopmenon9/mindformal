import MindFormal.Tools.GroupsWorld.ScalarHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The original continuous row is independent of its chosen horizon.
Horizon comparison is an identity of the original stopped L² integrals. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def horizonRow {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ T J) :
    OriginalRow ℱ μ S J := by
  refine ⟨fun j ↦ horizonRestrict hST (f j), ?_⟩
  exact @Memℓp.mono' J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ S)) 2
    (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) _ _
    (@lp.memℓp J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) f)
    (fun j ↦ horizonRestrict_norm hST (f j))

theorem horizonRow_apply {S T : ℝ≥0} (hST : S ≤ T)
    (f : OriginalRow ℱ μ T J) (j : J) :
    horizonRow hST f j = horizonRestrict hST (f j) := rfl

theorem horizonRow_norm {S T : ℝ≥0} (hST : S ≤ T)
    (f : OriginalRow ℱ μ T J) : ‖horizonRow hST f‖ ≤ ‖f‖ := by
  exact @lp.norm_mono J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ S))
    (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) 2 (by norm_num) _ _
    (fun j ↦ horizonRestrict_norm hST (f j))

theorem rowSlice_horizon (hB : BrownianFiltration μ ℱ B)
    {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    rowSlice hB S t (horizonRow hST f) = rowSlice hB T (min t S) f := by
  have hsmall := rowSlice_finiteSums hB S t (horizonRow hST f)
  have hbig := rowSlice_finiteSums hB T (min t S) f
  have heq : (fun s : Finset J ↦ ∑ j ∈ s,
      itoAt hB j S (min t S) (horizonRow hST f j)) =
      fun s : Finset J ↦ ∑ j ∈ s, itoAt hB j T (min (min t S) T) (f j) := by
    funext s
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun L : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 μ ↦ L (f j))
      (itoAt_horizon hB j hST (min_le_right t S))
    simpa only [ContinuousLinearMap.comp_apply, horizonRow_apply,
      min_eq_left ((min_le_right t S).trans hST)] using h
  rw [heq] at hsmall
  exact tendsto_nhds_unique hsmall hbig

theorem rowCont_horizon_at (hB : BrownianFiltration μ ℱ B)
    {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    rowCont hB S (horizonRow hST f) t =ᵐ[μ] rowCont hB T f (min t S) := by
  have hv := rowCont_version hB S t (horizonRow hST f)
  rw [rowSlice_horizon hB hST f t] at hv
  exact hv.trans
    (rowCont_version hB T (min t S) f).symm

/-- Horizon restrictions agree simultaneously at all times. -/
theorem rowCont_horizon (hB : BrownianFiltration μ ℱ B)
    {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t,
      rowCont hB S (horizonRow hST f) t ω = rowCont hB T f (min t S) ω := by
  refine continuous_versions_indistinguishable (rowCont_continuous hB S _) ?_
    (rowCont_horizon_at hB hST f)
  filter_upwards [rowCont_continuous hB T f] with ω hω
  exact hω.comp (continuous_id.min continuous_const)

end
end MindFormal.GroupsWorld
