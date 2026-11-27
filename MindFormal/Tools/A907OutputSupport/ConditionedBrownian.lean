import MindFormal.Tools.BrownianFiltration
import Mathlib.Probability.ConditionalProbability
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Brownian families survive conditioning on an event known at time zero,
and an enlargement of the filtration that the family's future increments
are independent of. Both statements concern the family itself; no run,
control or support event appears. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} {𝓔 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

theorem cond_eq_of_indep {𝒦 𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) (hi : Indep 𝒦 𝒜 μ)
    {G : Set Ω} (hG : MeasurableSet[𝒜] G) (hG0 : μ G ≠ 0) {E : Set Ω}
    (hE : MeasurableSet[𝒦] E) : μ[|G] E = μ E := by
  rw [cond_apply (h𝒜 _ hG), (Indep_iff _ _ _).mp hi.symm G E hG hE, ← mul_assoc,
    ENNReal.inv_mul_cancel hG0 (measure_ne_top _ _), one_mul]

/-- The σ-field of all increments of the family after `s`. -/
@[reducible] def incrementsAfter (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) z - B p.1 s z) inferInstance

variable {𝒢 : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ [IsProbabilityMeasure μ] in
theorem incrementPath_measurable (j : J) :
    Measurable[incrementsAfter B 0] (fun z ↦ fun t ↦ B j t z - B j 0 z) := by
  have hm : Measurable[incrementsAfter B 0]
      (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (0 + p.2) z - B p.1 0 z) :=
    Measurable.of_comap_le le_rfl
  have he : (fun z ↦ fun t ↦ B j t z - B j 0 z) =
      (fun f : J × ℝ≥0 → ℝ ↦ fun t ↦ f (j, t)) ∘
        (fun z ↦ fun p : J × ℝ≥0 ↦ B p.1 (0 + p.2) z - B p.1 0 z) := by
    funext z t
    simp only [Function.comp_apply, zero_add]
  rw [he]
  exact (Measurable.of_eval fun t ↦ measurable_pi_apply (j, t)).comp hm

omit [IsProbabilityMeasure μ] in
theorem incrementsAfter_le (hB : BrownianFiltration μ 𝒢 B) (s : ℝ≥0) :
    incrementsAfter B s ≤ mΩ := by
  apply Measurable.comap_le
  apply Measurable.of_eval
  intro p
  exact ((hB.adapted p.1 (s + p.2)).mono (𝒢.le _)).measurable.sub
    ((hB.adapted p.1 s).mono (𝒢.le _)).measurable

/-- **Conditioning on an event known at time zero keeps the Brownian family
and its filtration.** -/
theorem conditioned_brownian (hB : BrownianFiltration μ 𝒢 B) {G : Set Ω}
    (hG : MeasurableSet[𝒢 0] G) (hG0 : μ G ≠ 0) : BrownianFiltration μ[|G] 𝒢 B := by
  have hGm : MeasurableSet G := 𝒢.le 0 _ hG
  have hkeep : ∀ E, MeasurableSet[incrementsAfter B 0] E → μ[|G] E = μ E :=
    fun E hE ↦ cond_eq_of_indep (𝒢.le 0) (hB.future_independent 0).symm hG hG0 hE
  have hac : μ[|G] ≪ μ := cond_absolutelyContinuous
  have hmod : ∀ j, (fun z ↦ fun t ↦ B j t z) =ᵐ[μ] (fun z ↦ fun t ↦ B j t z - B j 0 z) := by
    intro j
    filter_upwards [(hB.brownian j).eval_zero_ae_eq_zero] with z hz
    funext t
    rw [hz, sub_zero]
  have hmodt : ∀ j t, B j t =ᵐ[μ] (fun z ↦ B j t z - B j 0 z) := by
    intro j t
    filter_upwards [hmod j] with z hz
    exact congrFun hz t
  refine ⟨fun j ↦ ?_, hB.adapted, ?_, fun s ↦ ?_⟩
  · -- the modification has the same finite-dimensional laws under conditioning
    have hpre : IsPreBrownianReal (fun t z ↦ B j t z - B j 0 z) μ :=
      (hB.brownian j).toIsPreBrownianReal.congr (hmodt j)
    have hcond : IsPreBrownianReal (fun t z ↦ B j t z - B j 0 z) μ[|G] := by
      refine ⟨fun I ↦ ?_⟩
      have hX : Measurable[incrementsAfter B 0]
          (fun z ↦ I.restrict (fun t ↦ B j t z - B j 0 z)) := by
        have hp := incrementPath_measurable (B := B) j
        let : MeasurableSpace Ω := incrementsAfter B 0
        exact Measurable.of_eval fun (t : I) ↦ (measurable_pi_apply (t : ℝ≥0)).comp hp
      have hXm : Measurable (fun z ↦ I.restrict (fun t ↦ B j t z - B j 0 z)) :=
        hX.mono (incrementsAfter_le hB 0) le_rfl
      refine ⟨hXm.aemeasurable, ?_⟩
      rw [← (hpre.hasLaw I).map_eq]
      ext S hS
      rw [Measure.map_apply hXm hS, Measure.map_apply hXm hS]
      exact hkeep _ (hX hS)
    refine ⟨hcond.congr fun t ↦ ?_, hac.ae_le (hB.brownian j).cont⟩
    exact (hac.ae_eq (hmodt j t)).symm
  · have hind : iIndepFun (fun j z ↦ fun t ↦ B j t z - B j 0 z) μ :=
      hB.joint_independent.congr hmod
    have hcond : iIndepFun (fun j z ↦ fun t ↦ B j t z - B j 0 z) μ[|G] := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
      intro S sets hsets
      have hset : ∀ j, j ∈ S → MeasurableSet[incrementsAfter B 0]
          ((fun z ↦ fun t ↦ B j t z - B j 0 z) ⁻¹' sets j) :=
        fun j hj ↦ incrementPath_measurable j (hsets j hj)
      rw [hkeep _ (Finset.measurableSet_biInter S hset), hind S hsets]
      exact Finset.prod_congr rfl fun j hj ↦ (hkeep _ (hset j hj)).symm
    exact hcond.congr fun j ↦ (hac.ae_eq (hmod j)).symm
  · rw [Indep_iff]
    intro t1 t2 h1 h2
    have hGs : MeasurableSet[𝒢 s] G := 𝒢.mono (bot_le : (0 : ℝ≥0) ≤ s) _ hG
    have hind := (Indep_iff _ _ _).mp (hB.future_independent s)
    have h2m : μ[|G] t2 = μ t2 :=
      cond_eq_of_indep (𝒢.le s) (hB.future_independent s).symm hGs hG0 h2
    rw [h2m, cond_apply hGm, cond_apply hGm, ← inter_assoc,
      hind _ _ (hGs.inter h1) h2, mul_assoc]

/-- The filtration enlarged at every time by a fixed σ-field. -/
def enlarged (ℱ : Filtration ℝ≥0 mΩ) (h𝓔 : 𝓔 ≤ mΩ) :
    Filtration ℝ≥0 mΩ where
  seq t := ℱ t ⊔ 𝓔
  mono' _ _ h := sup_le_sup_right (ℱ.mono h) _
  le' t := sup_le (ℱ.le t) h𝓔

omit [IsProbabilityMeasure μ] in
/-- A family whose future increments are independent of the present
together with `𝓔` stays Brownian for the enlarged filtration. -/
theorem enlarged_brownian {ℱ : Filtration ℝ≥0 mΩ} (hB : BrownianFiltration μ ℱ B)
    (h𝓔 : 𝓔 ≤ mΩ) (hjoint : ∀ s, Indep (ℱ s ⊔ 𝓔) (incrementsAfter B s) μ) :
    BrownianFiltration μ (enlarged ℱ h𝓔) B :=
  ⟨hB.brownian, fun j t ↦ (hB.adapted j t).mono le_sup_left, hB.joint_independent, hjoint⟩

end
end MindFormal.A907OutputSupport
