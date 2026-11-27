import MindFormal.Tools.GroupsWorld.ContinuousLimit
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Identification and martingale property of the continuous original row. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowApprox_slices_tendsto (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (fun n ↦ ∑ j ∈ fastSources hB T f n, itoAt hB j T (min t T) (f j))
      atTop (𝓝 (rowSlice hB T t f)) := by
  have h := ((conditionalL2 ℱ μ (min t T)).continuous.tendsto
    (rowIntegral hB T f)).comp (fastSources_tendsto hB T f)
  change Tendsto (fun n ↦ conditionalL2 ℱ μ (min t T)
    (∑ j ∈ fastSources hB T f n, ito hB j T (f j))) atTop
      (𝓝 (rowSlice hB T t f)) at h
  simpa only [map_sum, conditionalL2_ito] using h

/-- Every time slice of the single continuous version is the original
stopped finite-source L² limit. -/
theorem rowCont_version (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    rowCont hB T f t =ᵐ[μ] ⇑(rowSlice hB T t f) := by
  let s := min t T
  have hF : ∀ n, AEStronglyMeasurable (rowApprox hB T f n s) μ := fun n ↦
    (((rowApprox_martingale hB T f n).stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have hG : TendstoInMeasure μ (fun n ↦ rowApprox hB T f n s) atTop
      (rowCont hB T f t) := by
    refine tendstoInMeasure_of_tendsto_ae hF ?_
    filter_upwards [rowApprox_ae_uniform hB T f] with ω ⟨hu, _⟩
    exact hu.tendsto_at (Set.mem_Iic.mpr (min_le_right t T))
  have hLp : Tendsto
      (fun n ↦ ∑ j ∈ fastSources hB T f n, itoAt hB j T (min s T) (f j)) atTop
      (𝓝 (rowSlice hB T t f)) := by
    simpa only [s, rowSlice, min_assoc, min_self] using rowApprox_slices_tendsto hB T s f
  have hH : TendstoInMeasure μ (fun n ↦ rowApprox hB T f n s) atTop
      (⇑(rowSlice hB T t f)) :=
    (tendstoInMeasure_of_tendsto_Lp hLp).congr_left fun n ↦
      (finiteIntegral_version hB T f (fastSources hB T f n) s).symm
  exact tendstoInMeasure_ae_unique hG hH

theorem rowSlice_terminal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : rowSlice hB T T f = rowIntegral hB T f := by
  apply tendsto_nhds_unique (rowSlice_finiteSums hB T T f)
  simpa only [min_self, ito] using rowIntegral_finiteSums hB T f

/-- The constructed continuous process identifies L505's original row
integral at its horizon, without a supplied version hypothesis. -/
theorem rowCont_terminal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    rowCont hB T f T =ᵐ[μ] ⇑(rowIntegral hB T f) := by
  simpa only [rowSlice_terminal] using rowCont_version hB T T f

theorem rowSlice_setIntegral (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) {s t : ℝ≥0} (hst : s ≤ t)
    {F : Set Ω} (hF : MeasurableSet[ℱ s] F) :
    ∫ ω in F, (rowSlice hB T s f) ω ∂μ = ∫ ω in F, (rowSlice hB T t f) ω ∂μ := by
  rcases le_total s T with hsT | hTs
  · have hF1 : MeasurableSet[ℱ (min s T)] F := by rwa [min_eq_left hsT]
    have hF2 : MeasurableSet[ℱ (min t T)] F := ℱ.mono (le_min hst hsT) F hF
    have hi := (Lp.memLp (rowIntegral hB T f)).integrable one_le_two
    have h1 : (∫ ω in F, (rowSlice hB T s f) ω ∂μ)
        = ∫ ω in F, (rowIntegral hB T f) ω ∂μ := by
      rw [rowSlice, integral_congr_ae (ae_restrict_of_ae
        (conditionalL2_ae (ℱ := ℱ) (min s T) (rowIntegral hB T f)))]
      exact setIntegral_condExp (ℱ.le _) hi hF1
    have h2 : (∫ ω in F, (rowSlice hB T t f) ω ∂μ)
        = ∫ ω in F, (rowIntegral hB T f) ω ∂μ := by
      rw [rowSlice, integral_congr_ae (ae_restrict_of_ae
        (conditionalL2_ae (ℱ := ℱ) (min t T) (rowIntegral hB T f)))]
      exact setIntegral_condExp (ℱ.le _) hi hF2
    exact h1.trans h2.symm
  · simp only [rowSlice, min_eq_right hTs, min_eq_right (hTs.trans hst)]

/-- On a square-integrable stopped window the constructed process is a true
martingale on its original common filtration. This makes no global unstopped
integrability assertion. -/
theorem rowCont_martingale (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : Martingale (rowCont hB T f) ℱ μ := by
  have ha := rowCont_adapted hB T f
  have hi : ∀ t, Integrable (rowCont hB T f t) μ := fun t ↦
    ((Lp.memLp (rowSlice hB T t f)).integrable one_le_two).congr
      (rowCont_version hB T t f).symm
  refine ⟨ha, fun s t hst ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun F _ _ ↦ (hi s).integrableOn) (fun F hF _ ↦ ?_)
    (ha s).aestronglyMeasurable
  rw [integral_congr_ae (ae_restrict_of_ae (rowCont_version hB T s f)),
    integral_congr_ae (ae_restrict_of_ae (rowCont_version hB T t f))]
  exact rowSlice_setIntegral hB T f hst hF

end
end MindFormal.GroupsWorld
