import MindFormal.Run.GroupsWorld.ConditionalJoint
set_option linter.style.header false

/-! Conditional tests may use the entering history as well as the native
record. This is the edge identity used by finite history composition. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω X Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q] [MeasurableSpace R]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recordKernel_conditional_edge {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode)
    (f : X × R → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (enter ω, decode (code ω))) μ) :
    μ[fun ω ↦ f (enter ω, decode (code ω)) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f (enter ω, r) ∂recordKernel μ enter code decode (enter ω) := by
  have h := condExp_prod_ae_eq_integral_condDistrib he hc.aemeasurable
    (hf.comp_measurable (measurable_id.prodMap hd)) hi
  filter_upwards [h] with ω hω
  refine hω.trans ?_
  rw [recordKernel, Kernel.map_apply _ hd]
  exact (integral_map_of_stronglyMeasurable hd
    (hf.comp_measurable (measurable_const.prodMk measurable_id))).symm

theorem recordKernel_edge_integral {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode)
    (f : X × R → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (enter ω, decode (code ω))) μ) :
    ∫ ω, f (enter ω, decode (code ω)) ∂μ =
      ∫ ω, (∫ r, f (enter ω, r) ∂recordKernel μ enter code decode (enter ω)) ∂μ := by
  rw [← integral_condExp he.comap_le (f := fun ω ↦ f (enter ω, decode (code ω)))]
  exact integral_congr_ae (recordKernel_conditional_edge he hc hd f hf hi)

end
end MindFormal.GroupsWorld
