import MindFormal.Tools.A699Shared.ProgressiveIntegral
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

/-- Deterministic stopping of the direction is progressive; this lemma
does not alter or stop a native state process. -/
theorem progressive_time_min {Ω D : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → D}
    (hu : Progressive ℱ u) (H : ℝ≥0) : Progressive ℱ (fun t ω ↦ u (min t H) ω) := by
  intro T
  have hv := hu T
  let : MeasurableSpace Ω := ℱ T
  let f : Iic T × Ω → Iic T × Ω := fun p ↦
    (⟨min p.1.val H, show min p.1.val H ≤ T from
      (min_le_left _ _).trans p.1.property⟩, p.2)
  have hf : Measurable f := by
    apply Measurable.prodMk
    · apply Measurable.subtype_mk
      exact (measurable_subtype_coe.comp measurable_fst).min measurable_const
    · exact measurable_snd
  exact hv.comp_measurable hf

theorem restricted_rowCont_eq {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (K : ℝ≥0) (f g : OriginalRow ℱ μ K J) (χ : ℝ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (he : restrictRow K (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hτ) f =
      χ • restrictRow K (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hτ) g) :
    ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, rowCont hB K f t ω = χ * rowCont hB K g t ω := by
  filter_upwards [rowCont_smul hB K χ (restrictRow K
      (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ) g),
    rowCont_stopSet hB K g hτ, rowCont_stopSet hB K f hτ] with ω hs hg hf t ht
  have hh := hf t
  rw [he, hs t, hg t] at hh
  change χ * rowCont hB K g (min t (τ ω)) ω = rowCont hB K f (min t (τ ω)) ω at hh
  rw [min_eq_left ht] at hh
  exact hh.symm

end MindFormal.A709HeldConcepts
