import MindFormal.Run.GroupsWorld.ConditionalImage
import Mathlib.Probability.Kernel.Composition.Lemmas
set_option linter.style.header false

/-! The disintegrated image reconstructs the actual joint experiment.
Nested retained information gives the tower law for its actual reads. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω X Y Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
  [MeasurableSpace R] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recordKernel_jointlaw {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode) :
    (μ.map enter) ⊗ₘ recordKernel μ enter code decode =
      μ.map (fun ω ↦ (enter ω, decode (code ω))) := by
  rw [recordKernel, encounterKernel, Measure.compProd_map hd,
    compProd_map_condDistrib he.aemeasurable hc.aemeasurable,
    Measure.map_map (measurable_id.prodMap hd) (he.prodMk hc)]
  rfl

theorem recordKernel_tower {past : Ω → X} {later : Ω → Y}
    {code : Ω → Q} {decode : Q → R}
    (hp : Measurable past) (hl : Measurable later) (hc : Measurable code)
    (hd : Measurable decode)
    (hn : MeasurableSpace.comap past inferInstance ≤
      MeasurableSpace.comap later inferInstance)
    (f : R → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (decode (code ω))) μ) :
    μ[fun ω ↦ ∫ r, f r ∂recordKernel μ later code decode (later ω) |
      MeasurableSpace.comap past inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂recordKernel μ past code decode (past ω) := by
  have h₁ := recordKernel_conditional_read μ later code hl hc hd f hf hi
  have h₀ := recordKernel_conditional_read μ past code hp hc hd f hf hi
  exact (condExp_congr_ae h₁.symm).trans
    ((condExp_condExp_of_le hn hl.comap_le).trans h₀)

omit [MeasurableSpace Ω] in
theorem retained_update_nested (past : Ω → X) (next : Ω → Y) :
    MeasurableSpace.comap past inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (past ω, next ω)) inferInstance := by
  have hm : Measurable[MeasurableSpace.comap
      (fun ω ↦ (past ω, next ω)) inferInstance] (fun ω ↦ (past ω, next ω)) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_fst.comp hm).comap_le

end
end MindFormal.GroupsWorld
