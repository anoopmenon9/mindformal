import MindFormal.Tools.A695LearningValue.SourceWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The entire original compact source window after a deterministic cut is
independent of every random element known at that cut. Continuous versions
are identified through their evaluation sigma algebra, not through an
assumed measurable subset of the uncountable product. -/
theorem sourceWindow_independent [Countable J] (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) {X : Ω → S} (hX : Measurable[ℱ s] X) :
    IndepFun X (sourceWindow hB s H) μ := by
  let E := Icc (0 : ℝ≥0) H
  let ev : (J → C(E, ℝ)) → (J × E → ℝ) := fun f p ↦ f p.1 p.2
  let R : (J × ℝ≥0 → ℝ) → (J × E → ℝ) := fun f p ↦ f (p.1,p.2)
  have hmR : Measurable R :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,(p.2 : ℝ≥0))
  have he : (inferInstance : MeasurableSpace (J → C(E, ℝ))) =
      MeasurableSpace.comap ev inferInstance := by
    change (⨆ j : J, (borel C(E, ℝ)).comap (fun f : J → C(E, ℝ) ↦ f j)) =
      MeasurableSpace.comap ev (⨆ p : J × E,
        (borel ℝ).comap (fun f : J × E → ℝ ↦ f p))
    simp_rw [ContinuousMap.borel_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rw [iSup_prod]
    rfl
  have hraw : IndepFun X (fun ω (p : J × E) ↦ B p.1 (s+p.2) ω-B p.1 s ω) μ := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hB.future_independent s) ?_) hX.comap_le
    change (inferInstance : MeasurableSpace (J × E → ℝ)).comap
      (R ∘ (fun ω (p : J × ℝ≥0) ↦ B p.1 (s+p.2) ω-B p.1 s ω)) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmR.comap_le
  have hv : (fun ω (p : J × E) ↦ B p.1 (s+p.2) ω-B p.1 s ω) =ᵐ[μ]
      ev ∘ sourceWindow hB s H := by
    filter_upwards [sourceWindow_original hB s H] with ω hω
    funext p
    exact (hω p.1 p.2).symm
  have hh := hraw.congr Filter.EventuallyEq.rfl hv
  rw [IndepFun_iff_Indep] at hh ⊢
  change Indep _ ((inferInstance : MeasurableSpace (J → C(E, ℝ))).comap
    (sourceWindow hB s H)) μ
  rw [he,MeasurableSpace.comap_comp]
  exact hh

end
end MindFormal.A695LearningValue
