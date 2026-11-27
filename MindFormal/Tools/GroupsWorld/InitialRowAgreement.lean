import MindFormal.Tools.GroupsWorld.BandProcess
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Equality of original integrals on an event known at time zero.
This is a path identity on the original ground, including all read times. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem measurableSet_initial_event (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.2 ∈ E} := by
  have he : {z : ℝ≥0 × Ω | z.2 ∈ E} =
      ({0} ×ˢ E) ∪ (Ioi 0 ×ˢ E) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hz
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ z.1) with h | h
      · exact Or.inl ⟨h.symm, hz⟩
      · exact Or.inr ⟨h, hz⟩
    · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod hE).union
    (measurableSet_predictable_Ioi_prod hE)

theorem initialRow_ae (T : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ j,
      initialRow T E hE f j z = E.indicator (fun ω ↦ f j (z.1, ω)) z.2 := by
  classical
  have hj (j : J) := coeFn_mulBand T (bot_le : (0 : ℝ≥0) ≤ T)
    (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE)
    (C := 1) (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]) (f j)
  filter_upwards [ae_all_iff.mpr hj, ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) T]
    with z hz ht j
  change mulBand T _ _ _ _ (f j) z = _
  rw [hz j]
  change (Ioc 0 T).indicator (fun _ ↦ (E.indicator fun _ ↦ (1 : ℝ)) z.2) z.1 *
    f j z = _
  rw [indicator_of_mem ht.1]
  by_cases hω : z.2 ∈ E <;> simp [hω]

theorem rowCont_eq_on_initial (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E)
    (f g : OriginalRow ℱ μ T J)
    (hfg : ∀ᵐ z ∂(predMeasure ℱ μ T), z.2 ∈ E → ∀ j, f j z = g j z) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∀ t, rowCont hB T f t ω = rowCont hB T g t ω := by
  have he : initialRow T E hE f = initialRow T E hE g := by
    apply Subtype.ext
    funext j
    apply Lp.ext
    filter_upwards [initialRow_ae T E hE f, initialRow_ae T E hE g, hfg] with z hf hg h
    rw [hf j, hg j]
    by_cases hz : z.2 ∈ E
    · simpa only [indicator_of_mem hz] using h hz j
    · simp only [indicator_of_notMem hz]
  filter_upwards [rowCont_initialRow hB T E hE f,
    rowCont_initialRow hB T E hE g] with ω hf hg hω t
  have h := (hf t).symm.trans (congrArg (fun r ↦ rowCont hB T r t ω) he |>.trans (hg t))
  simpa only [indicator_of_mem hω] using h

end
end MindFormal.GroupsWorld
