import MindFormal.Run.EncounterKernel
import MindFormal.Tools.GroupsWorld.RawInput
import Mathlib.Probability.Kernel.Composition.MapComap
set_option linter.style.header false

/-!
GW1.10–11's disintegration/pushforward adapter. The conditional distribution is
constructed from the actual joint law of the supplied measurable variables;
no kernel is an input. Its output is the decoded record, which need not itself
be standard Borel. The auxiliary code is not entering information.

This adapter does not construct a native run or identify arbitrary supplied
variables with native records. Those are separate GW1 obligations.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω X Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q] [MeasurableSpace R]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Disintegrate the actual code jointly with the entering history, then
push the code out of the answer. Conditioning remains on `enter` alone. -/
def recordKernel (enter : Ω → X) (code : Ω → Q) (decode : Q → R) : Kernel X R :=
  (encounterKernel μ enter code).map decode

theorem recordKernel_apply (enter : Ω → X) (code : Ω → Q) {decode : Q → R}
    (hd : Measurable decode) (x : X) {s : Set R} (hs : MeasurableSet s) :
    recordKernel μ enter code decode x s =
      encounterKernel μ enter code x (decode ⁻¹' s) :=
  Kernel.map_apply' _ hd x hs

theorem recordKernel_probability (enter : Ω → X) (code : Ω → Q) {decode : Q → R}
    (hd : Measurable decode) : IsMarkovKernel (recordKernel μ enter code decode) := by
  unfold recordKernel encounterKernel
  exact Kernel.IsMarkovKernel.map _ hd

/-- The conditional identity holds for each integrable measurable read of
the actual decoded variable. The hypothesis on integrability is retained
for unbounded reads; no moment estimate is obtained from disintegration. -/
theorem recordKernel_conditional_read (enter : Ω → X) (code : Ω → Q)
    {decode : Q → R} (he : Measurable enter) (hc : Measurable code)
    (hd : Measurable decode) (f : R → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (decode (code ω))) μ) :
    μ[fun ω ↦ f (decode (code ω)) | MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂recordKernel μ enter code decode (enter ω) := by
  have h := encounter_conditional_read μ enter code he hc (f ∘ decode)
    (hf.comp_measurable hd) hi
  filter_upwards [h] with ω hω
  refine hω.trans ?_
  rw [recordKernel, Kernel.map_apply _ hd]
  exact (integral_map_of_stronglyMeasurable hd hf).symm

/-- Every bounded measurable read satisfies the same identity. Boundedness
is used to prove integrability on the actual probability space. -/
theorem recordKernel_conditional_bounded (enter : Ω → X) (code : Ω → Q)
    {decode : Q → R} (he : Measurable enter) (hc : Measurable code)
    (hd : Measurable decode) (f : R → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C) :
    μ[fun ω ↦ f (decode (code ω)) | MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂recordKernel μ enter code decode (enter ω) := by
  apply recordKernel_conditional_read μ enter code he hc hd f hf.stronglyMeasurable
  exact Integrable.of_bound (hf.comp (hd.comp hc)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ hC (decode (code ω)))

end
end MindFormal.GroupsWorld
