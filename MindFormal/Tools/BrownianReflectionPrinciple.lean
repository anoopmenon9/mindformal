import MindFormal.Tools.BrownianReflection
import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! The reflection principle for the actual maximum event of a continuous Brownian path. -/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- Reflection at the capped first hit exchanges a hit ending below the barrier and a reflected
endpoint above it. This is a deterministic continuous-path identity. -/
theorem reflect_hit_event (j : J) {a : ℝ} {T : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ B j t ω)) (h0 : B j 0 ω ≤ a) :
    (a < reflectAt B (cappedLevelHit (B j) a T ω) ω j T) ↔
      (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < a := by
  rw [reflectAt, min_eq_right (cappedLevelHit_le (B j) a T ω)]
  by_cases hh : ∃ t ≤ T, a ≤ B j t ω
  · rw [cappedLevelHit_contact hc h0 hh]
    constructor
    · intro h; exact ⟨hh, by linarith⟩
    · rintro ⟨_, h⟩; linarith
  · rw [cappedLevelHit_eq_of_no_hit hc hh]
    have hT : B j T ω < a := lt_of_not_ge fun h ↦ hh ⟨T, le_rfl, h⟩
    constructor
    · intro h; linarith
    · rintro ⟨h, _⟩; exact (hh h).elim

/-- The reflected portion of the first-hit event has exactly the upper Gaussian-tail mass. -/
theorem measure_hit_below_eq_above [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) :
    μ {ω | (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < a} = μ {ω | a < B j T ω} := by
  let τ := cappedLevelHit (B j) a T
  have hτ := isStoppingTime_cappedLevelHit (hB.adapted j) hc a T
  have hm : AEMeasurable (fun ω ↦ reflectAt B (τ ω) ω j T) μ :=
    ((hB.aemeasurable_randomTime j
      (measurable_const.min (measurable_finiteTime hτ))).const_mul 2).sub
        (hB.measurable j T).aemeasurable
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν (Ioi a)) (hB.map_reflect_stopping_eval hτ j T)
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ioi,
    Measure.map_apply (hB.measurable j T) measurableSet_Ioi] at hmap
  refine (measure_congr ?_).trans hmap
  filter_upwards [(hB.brownian j).hasLaw_eval 0 |>.ae_eq_const_of_gaussianReal] with ω hω
  exact propext (reflect_hit_event j (hc ω) (hω ▸ ha)).symm

/-- The first-hit distribution, before eliminating the zero-probability boundary atom. -/
theorem measureReal_hit_eq_tails [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) :
    μ.real {ω | ∃ t ≤ T, a ≤ B j t ω} =
      μ.real {ω | a ≤ B j T ω} + μ.real {ω | a < B j T ω} := by
  have hsplit : {ω | ∃ t ≤ T, a ≤ B j t ω} =
      {ω | a ≤ B j T ω} ∪ {ω | (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < a} := by
    ext ω
    constructor
    · intro hh
      by_cases h : a ≤ B j T ω
      · exact Or.inl h
      · exact Or.inr ⟨hh, lt_of_not_ge h⟩
    · rintro (h | ⟨h, _⟩)
      · exact ⟨T, le_rfl, h⟩
      · exact h
  have hd : Disjoint {ω | a ≤ B j T ω}
      {ω | (∃ t ≤ T, a ≤ B j t ω) ∧ B j T ω < a} :=
    disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h1) h2.2
  rw [hsplit, measureReal_union' hd (measurableSet_le measurable_const (hB.measurable j T))]
  congr 1
  exact congrArg ENNReal.toReal (hB.measure_hit_below_eq_above j hc ha T)

/-- Brownian reflection principle: hitting a positive level by a positive horizon has twice
the endpoint upper-tail probability. The maximum event includes contact at the horizon. -/
theorem reflection_principle_of_continuous [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {a : ℝ} (ha : 0 ≤ a)
    {T : ℝ≥0} (hT : T ≠ 0) :
    μ.real {ω | ∃ t ≤ T, a ≤ B j t ω} = 2 * (gaussianReal 0 T).real (Ici a) := by
  have hmap := (hB.brownian j).hasLaw_eval T |>.map_eq
  have hcTail : μ.real {ω | a ≤ B j T ω} = (gaussianReal 0 T).real (Ici a) := by
    simp only [Measure.real]
    rw [← hmap, Measure.map_apply (hB.measurable j T) measurableSet_Ici]
    rfl
  have hoTail : μ.real {ω | a < B j T ω} = (gaussianReal 0 T).real (Ioi a) := by
    simp only [Measure.real]
    rw [← hmap, Measure.map_apply (hB.measurable j T) measurableSet_Ioi]
    rfl
  have : NullSingletonClass (gaussianReal (0 : ℝ) T) := nullSingletonClass_gaussianReal hT
  rw [hB.measureReal_hit_eq_tails j hc ha T, hcTail, hoTail]
  have he : (gaussianReal 0 T).real (Ioi a) = (gaussianReal 0 T).real (Ici a) := by
    have hn : ∀ᵐ x ∂(gaussianReal 0 T), x ≠ a := by simp [ae_iff]
    apply measureReal_congr
    filter_upwards [hn] with x hx
    apply propext
    change a < x ↔ a ≤ x
    exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h hx.symm⟩
  rw [he, two_mul]

/-- A measurable scalar Brownian motion supplies the one-source natural-filtration instance.
It is used internally to transfer a law intrinsic to Brownian paths to an arbitrary realization. -/
theorem singleton_natural {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X μ)
    (hm : ∀ t, Measurable (X t)) :
    BrownianFiltration μ (Filtration.natural X (fun t ↦ (hm t).stronglyMeasurable))
      (fun _ : Unit ↦ X) where
  brownian _ := hX
  adapted _ := Filtration.stronglyAdapted_natural (fun t ↦ (hm t).stronglyMeasurable)
  joint_independent := by
    have := hX.isGaussianProcess.isProbabilityMeasure
    exact iIndepFun.of_subsingleton
  future_independent s := by
    rw [Filtration.natural_eq_comap X _ s]
    have h := (hX.indepFun_shift s).comp
      (φ := fun x : ℝ≥0 → ℝ ↦ fun p : Unit × ℝ≥0 ↦ x p.2) (ψ := id)
      (by fun_prop) measurable_id
    exact h.symm

/-- Reflection principle for any Brownian realization, with only almost-sure path continuity.
It therefore applies directly to each source of the ground without completing its filtration. -/
theorem reflection_principle {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X μ)
    {a : ℝ} (ha : 0 ≤ a) {T : ℝ≥0} (hT : T ≠ 0) :
    μ.real {ω | ∃ t ≤ T, a ≤ X t ω} = 2 * (gaussianReal 0 T).real (Ici a) := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  let Y := hX.toIsPreBrownianReal.mk X
  have hY := hX.toIsPreBrownianReal.isBrownianReal_mk
  have hB := singleton_natural hY hX.toIsPreBrownianReal.measurable_mk
  have hp := hB.reflection_principle_of_continuous () hX.toIsPreBrownianReal.continuous_mk ha hT
  refine (measureReal_congr ?_).trans hp
  filter_upwards [hX.mk_ae_forall_eq] with ω hω
  exact propext (by simp only [hω])

end
end MindFormal.BrownianFiltration
