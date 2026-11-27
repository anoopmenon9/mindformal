import MindFormal.Tools.GroupsWorld.UniformSampling
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Predictable restriction and stopping of the original continuous row. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

theorem restrictPred_norm (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖restrictPred S hS f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).indicator hS).toLp _‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _ hS)

/-- Restrict every original source coordinate by the same predictable set. -/
def restrictRow (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : OriginalRow ℱ μ T J) :
    OriginalRow ℱ μ T J := by
  refine ⟨fun j ↦ restrictPred S hS (f j), ?_⟩
  exact @Memℓp.mono' J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
    (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) _ _
    (@lp.memℓp J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) f)
    (fun j ↦ restrictPred_norm T S hS (f j))

theorem restrictRow_apply (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : OriginalRow ℱ μ T J) (j : J) :
    restrictRow T S hS f j = restrictPred S hS (f j) := rfl

theorem restrictRow_norm (T : ℝ≥0) (S : Set (ℝ≥0 × Ω))
    (hS : MeasurableSet[ℱ.predictable] S) (f : OriginalRow ℱ μ T J) :
    ‖restrictRow T S hS f‖ ≤ ‖f‖ := by
  exact @lp.norm_mono J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) 2 (by norm_num) _ _
    (fun j ↦ restrictPred_norm T S hS (f j))

variable [IsProbabilityMeasure μ]

theorem rowCont_min (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (u : ℝ≥0) :
    rowCont hB T f (min u T) = rowCont hB T f u := by
  simp only [rowCont, min_assoc, min_self]

theorem finiteIntegral_min (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (s : Finset J) (u : ℝ≥0) : finiteIntegral B T f s (min u T) = finiteIntegral B T f s u := by
  funext ω
  simp only [finiteIntegral, itoCont_min]

theorem finiteIntegral_stopSet (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (s : Finset J) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t,
      finiteIntegral B T (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f) s t ω
        = stoppedProcess (finiteIntegral B T f s) τ t ω := by
  filter_upwards [ae_all_iff.mpr fun j : s ↦ itoCont_stopSet_all hB j T (f j) hτ]
    with ω hω t
  simp only [finiteIntegral, stoppedProcess]
  exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, hj⟩ t

end
end MindFormal.GroupsWorld
