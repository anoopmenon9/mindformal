import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! (C8)'s failure term: after a fixed cut c, the event that some selected loaded
source increment leaves its budget within the query length is independent of the
information at c and has chance at most Σ 2exp(-b²/(2|row|²H)); so a past event
keeps at least (1 - q_Q) of its mass with every budget held. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {J D : Type*} [Fintype J] [Fintype D]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The query budget failure event after the cut c. -/
def budgetFailure (B : J → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (rows : D → J → ℝ) (bud : D → ℝ)
    (Hq : ℝ≥0) : Set Ω :=
  (BrownianFiltration.futureAt B (fun _ ↦ c)) ⁻¹' RestartedExcursion.sampled rows bud Hq

omit [IsProbabilityMeasure μ] [Fintype D] in
theorem budget_held (hB : BrownianFiltration μ ℱ B) (c : ℝ≥0) (rows : D → J → ℝ)
    (bud : D → ℝ) (Hq : ℝ≥0) :
    ∀ᵐ ω ∂μ, ω ∉ budgetFailure B c rows bud Hq →
      ∀ d, ∀ t ≤ Hq, |∑ j, rows d j * (B j (c + t) ω - B j c ω)| < bud d := by
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).cont] with ω hc hω d t ht
  by_contra hcon
  push Not at hcon
  apply hω
  have hcf : ∀ j, Continuous (BrownianFiltration.futureAt B (fun _ ↦ c) ω j) := by
    intro j
    change Continuous fun t ↦ B j (c + t) ω - B j c ω
    exact ((hc j).comp (continuous_const.add continuous_id)).sub continuous_const
  exact (RestartedExcursion.sampled_iff rows bud Hq _ hcf).mpr ⟨d, t, ht, hcon⟩

theorem budget_failure_price (hB : BrownianFiltration μ ℱ B) (c : ℝ≥0) (rows : D → J → ℝ)
    (bud : D → ℝ) (hbud : ∀ d, 0 < bud d) (Hq : ℝ≥0) (hHq : 0 < Hq) :
    μ.real (budgetFailure B c rows bud Hq) ≤
      ∑ d ∈ Finset.univ.filter (fun d ↦ rows d ≠ 0),
        2 * Real.exp (-(bud d ^ 2 / (2 * loadNormSq (rows d) * Hq))) := by
  classical
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ ((c : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const ℱ c
  let S := RestartedExcursion.sampled rows bud Hq
  have hs := RestartedExcursion.sampled_measurable rows bud Hq
  have he : (fun ω j t ↦ B j t ω) ⁻¹' S =ᵐ[μ]
      {ω | ∃ d, ∃ t ≤ Hq, bud d ≤ |loadedSum (rows d) B t ω|} := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).cont] with ω hc
    exact propext (RestartedExcursion.sampled_iff rows bud Hq _ hc)
  change μ.real ((BrownianFiltration.futureAt B (fun _ ↦ c)) ⁻¹' S) ≤ _
  rw [← map_measureReal_apply_of_aemeasurable (hB.aemeasurable_futureAt hτ) hs,
    hB.map_futureAt_eq_paths hτ,
    map_measureReal_apply_of_aemeasurable
      ((Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable) hs,
    measureReal_congr he]
  have hp := loaded_excursion_union hB.brownian hB.joint_independent rows Hq hHq bud
    (fun d ↦ Real.sqrt (loadNormSq (rows d))) hbud (fun _ ↦ le_rfl)
  simpa only [Real.sq_sqrt (loadNormSq_nonneg _)] using hp

/-- A past event keeps at least (1 - q_Q) of its mass with every budget held. -/
theorem budget_keeps_mass (hB : BrownianFiltration μ ℱ B) (c : ℝ≥0) (rows : D → J → ℝ)
    (bud : D → ℝ) (hbud : ∀ d, 0 < bud d) (Hq : ℝ≥0) (hHq : 0 < Hq) (A : Set Ω)
    (hA : MeasurableSet[ℱ c] A) :
    μ.real A * (1 - ∑ d ∈ Finset.univ.filter (fun d ↦ rows d ≠ 0),
        2 * Real.exp (-(bud d ^ 2 / (2 * loadNormSq (rows d) * Hq)))) ≤
      μ.real (A \ budgetFailure B c rows bud Hq) := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ ((c : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const ℱ c
  set Q := budgetFailure B c rows bud Hq
  have hsQ : MeasurableSet[MeasurableSpace.comap (BrownianFiltration.futureAt B (fun _ ↦ c))
      inferInstance] Q := ⟨_, RestartedExcursion.sampled_measurable rows bud Hq, rfl⟩
  have hA' : MeasurableSet[hτ.measurableSpace] A := by
    rw [IsStoppingTime.measurableSpace_const]; exact hA
  have hind := (Indep_iff _ _ μ).mp (hB.futureAt_indep hτ) Q A hsQ hA'
  have hQnull : NullMeasurableSet Q μ :=
    (hB.aemeasurable_futureAt hτ).nullMeasurableSet_preimage
      (RestartedExcursion.sampled_measurable rows bud Hq)
  have hsplit := measure_inter_add_sdiff₀ A hQnull
  have hfin : μ (A ∩ Q) ≠ ⊤ := measure_ne_top _ _
  have hreal : μ.real (A ∩ Q) + μ.real (A \ Q) = μ.real A := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add hfin (measure_ne_top _ _), hsplit]
  have hmul : μ.real (A ∩ Q) = μ.real Q * μ.real A := by
    simp only [Measure.real]
    rw [inter_comm, hind, ENNReal.toReal_mul]
  have hp := budget_failure_price hB c rows bud hbud Hq hHq
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  nlinarith

end
end MindFormal.A798CoPresentRecruit
