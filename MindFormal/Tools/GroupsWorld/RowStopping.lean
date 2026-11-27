import MindFormal.Tools.GroupsWorld.StoppedRow
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Stopping compatibility for the original countable-source row process. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The same finite sums converge at a bounded random read time. -/
theorem rowCont_sample_finiteSums (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T) :
    TendstoInMeasure μ (fun s : Finset J ↦ fun ω ↦ finiteIntegral B T f s (τ ω) ω)
      atTop (fun ω ↦ rowCont hB T f (τ ω) ω) := by
  have hm : ∀ s : Finset J, ∀ t, Measurable fun ω ↦
      rowCont hB T f t ω - finiteIntegral B T f s t ω := fun s t ↦
    (((rowCont_martingale hB T f).stronglyAdapted t).mono (ℱ.le t)).measurable.sub
      (((finiteIntegral_martingale hB T f s).stronglyAdapted t).mono (ℱ.le t)).measurable
  have hc : ∀ s : Finset J, ∀ᵐ ω ∂μ, Continuous fun t ↦
      rowCont hB T f t ω - finiteIntegral B T f s t ω := by
    intro s
    filter_upwards [rowCont_continuous hB T f, finiteIntegral_continuous hB T f s]
      with ω hf hs
    exact hf.sub hs
  have h0 := tendstoInMeasure_sample_zero hm hc T (rowCont_finiteSums_S2 hB T f) τ hτ
  rw [tendstoInMeasure_iff_enorm] at h0 ⊢
  intro ε hε hεtop
  simpa only [sub_zero, enorm_sub_rev] using h0 ε hε hεtop

/-- Cutting the original loading at a stopping time identifies the stopped
continuous process. Countability is used only to take a common exhaustion. -/
theorem rowCont_stopSet_at [Countable J] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (t : ℝ≥0) :
    rowCont hB T (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f) t
      =ᵐ[μ] stoppedProcess (rowCont hB T f) τ t := by
  classical
  let g := restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f
  obtain ⟨s, _, hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset J)
  let r : Ω → ℝ≥0 := fun ω ↦ min (min (t : WithTop ℝ≥0) (τ ω)).untopA T
  have hr : ∀ ω, r ω ≤ T := fun _ ↦ min_le_right _ _
  have hun : TendstoInMeasure μ (fun n ω ↦ finiteIntegral B T f (s n) (r ω) ω) atTop
      (fun ω ↦ rowCont hB T f (r ω) ω) :=
    (rowCont_sample_finiteSums hB T f r hr).comp hs
  have hcut : TendstoInMeasure μ (fun n ↦ finiteIntegral B T g (s n) t) atTop
      (rowCont hB T g t) := by
    have hLp := (rowSlice_finiteSums hB T t g).comp hs
    have hmeasure := (tendstoInMeasure_of_tendsto_Lp hLp).congr_left fun n ↦
      (finiteIntegral_version hB T g (s n) t).symm
    exact hmeasure.congr_right (rowCont_version hB T t g).symm
  have hfinite : ∀ n, finiteIntegral B T g (s n) t =ᵐ[μ]
      fun ω ↦ finiteIntegral B T f (s n) (r ω) ω := by
    intro n
    filter_upwards [finiteIntegral_stopSet hB T f (s n) hτ] with ω hω
    rw [hω t]
    exact (congrFun (finiteIntegral_min T f (s n) _) ω).symm
  have heq := tendstoInMeasure_ae_unique (hcut.congr_left hfinite) hun
  filter_upwards [heq] with ω hω
  exact hω.trans (congrFun (rowCont_min hB T f _) ω)

/-- One probability-one set identifies the two stopped processes at all
times, so stopping can be used in subsequent localization and pasting. -/
theorem rowCont_stopSet [Countable J] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t,
      rowCont hB T (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f) t ω
        = stoppedProcess (rowCont hB T f) τ t ω := by
  refine ae_forall_eq_of_continuous (rowCont_continuous hB T _) ?_
    (rowCont_stopSet_at hB T f hτ)
  filter_upwards [rowCont_continuous hB T f] with ω hω
  exact hω.comp (continuous_untopA_min (τ ω))

end
end MindFormal.GroupsWorld
