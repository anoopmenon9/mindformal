import MindFormal.Run.GroupsWorld.ConditionalSurvival
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option linter.style.header false

/-! Actual native disintegration, positive-mass refusal normalization and TX4.1.
The context retains a complete first-round record, not only its response label. -/

namespace MindFormal.RefusalRoutes
noncomputable section
open MeasureTheory ProbabilityTheory Set

variable {Ω X Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q] [MeasurableSpace R]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def selectedLaw (μ : Measure Ω) (context : Ω → X) (refusal : Set X) : Measure X :=
  ProbabilityTheory.cond (μ.map context) refusal

theorem selectedLaw_probability {context : Ω → X} (hc : Measurable context)
    {refusal : Set X} (hr : MeasurableSet refusal)
    (hp : 0 < μ.real (context ⁻¹' refusal)) :
    IsProbabilityMeasure (selectedLaw μ context refusal) := by
  have : IsProbabilityMeasure (μ.map context) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  apply cond_isProbabilityMeasure
  rw [Measure.map_apply hc hr]
  exact fun h ↦ by simp [Measure.real, h] at hp

omit [IsProbabilityMeasure μ] in
theorem integral_selectedLaw {context : Ω → X} (hc : Measurable context)
    {refusal : Set X} (hr : MeasurableSet refusal)
    {f : X → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂selectedLaw μ context refusal =
      (∫ ω in context ⁻¹' refusal, f (context ω) ∂μ) / μ.real (context ⁻¹' refusal) := by
  rw [selectedLaw, ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_map hr hf.aestronglyMeasurable hc.aemeasurable,
    ENNReal.toReal_inv, Measure.map_apply hc hr]
  simp only [smul_eq_mul, Measure.real, div_eq_mul_inv, mul_comm]

theorem conditional_selected_read {context : Ω → X} {code : Ω → Q} {decode : Q → R}
    (hc : Measurable context) (hq : Measurable code) (hd : Measurable decode)
    {refusal : Set X} (hr : MeasurableSet refusal) {accept : Set R}
    (ha : MeasurableSet accept) :
    ∫ x, (GroupsWorld.recordKernel μ context code decode x).real accept
      ∂selectedLaw μ context refusal =
      μ.real ((context ⁻¹' refusal) ∩ ((decode ∘ code) ⁻¹' accept)) /
        μ.real (context ⁻¹' refusal) := by
  let g : X → ℝ := fun x ↦ (GroupsWorld.recordKernel μ context code decode x).real accept
  have hg : Measurable g := ENNReal.measurable_toReal.comp
    ((GroupsWorld.recordKernel μ context code decode).measurable_coe ha)
  rw [integral_selectedLaw hc hr hg]
  congr 1
  have hR : MeasurableSet[MeasurableSpace.comap context inferInstance]
      (context ⁻¹' refusal) := (measurable_iff_comap_le.mpr le_rfl) hr
  have hi : Integrable (((decode ∘ code) ⁻¹' accept).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hd.comp hq) ha)
  calc
    _ = ∫ ω in context ⁻¹' refusal,
        μ[(((decode ∘ code) ⁻¹' accept).indicator (1 : Ω → ℝ)) |
          MeasurableSpace.comap context inferInstance] ω ∂μ := by
      apply setIntegral_congr_ae (hc hr)
      exact (GroupsWorld.recordKernel_conditional_set (μ := μ) hc hq hd ha).symm.mono
        (fun _ h _ ↦ h)
    _ = _ := by
      rw [setIntegral_condExp hc.comap_le hi hR,
        setIntegral_indicator ((hd.comp hq) ha)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]

theorem selection_continuation (ν νR : Measure X) (actual baseline : X → ℝ)
    (ha : Integrable actual νR) (hb : Integrable baseline νR) :
    (∫ x, actual x ∂νR) - (∫ x, baseline x ∂ν) =
      ((∫ x, baseline x ∂νR) - (∫ x, baseline x ∂ν)) +
      (∫ x, actual x - baseline x ∂νR) := by
  rw [integral_sub ha hb]
  ring

end
end MindFormal.RefusalRoutes
