import MindFormal.Run.GroupContinuation
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Integral
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {S Y J : Type*} [MeasurableSpace S] [MeasurableSpace Y] [Fintype J]

/-- Push a fresh joint Wiener source through a measurable update. -/
def sourceUpdateKernel (update : S × (J → ℝ≥0 → ℝ) → Y) : Kernel S Y :=
  ((Kernel.id : Kernel S S).prod
    (Kernel.const S (Measure.pi (fun _ : J ↦ gaussianLimit)))).map update

/-- A measurable update driven by fresh sources is a Markov kernel. -/
theorem sourceUpdateKernel_markov (update : S × (J → ℝ≥0 → ℝ) → Y)
    (hu : Measurable update) : IsMarkovKernel (sourceUpdateKernel update) :=
  Kernel.IsMarkovKernel.map _ hu

theorem sourceUpdateKernel_apply (update : S × (J → ℝ≥0 → ℝ) → Y)
    (hu : Measurable update) (s : S) :
    sourceUpdateKernel update s =
      (Measure.pi (fun _ : J ↦ gaussianLimit)).map (fun z ↦ update (s, z)) := by
  rw [sourceUpdateKernel, Kernel.map_apply _ hu, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hu measurable_prodMk_left]
  rfl

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- The joint continuous-source law includes the world's private sources.
Strong Markov identifies this same law after every finite encounter. -/
def AdmittedGroup.freshLaw (E : AdmittedGroup Ω A N n T Λ J) :=
  E.ground.μ.map E.world.sources

instance AdmittedGroup.freshLaw_probability (E : AdmittedGroup Ω A N n T Λ J) :
    IsProbabilityMeasure E.freshLaw := by
  have := E.ground.probability
  unfold AdmittedGroup.freshLaw
  infer_instance

/-- A kernel from the constructed retained state to the entire native
continuation, including physical paths, timed records and received input. -/
def AdmittedGroup.continuationKernel (E : AdmittedGroup Ω A N n T Λ J) :
    Kernel E.ReplayState E.Continuation :=
  ((Kernel.id : Kernel E.ReplayState E.ReplayState).prod
    (Kernel.const E.ReplayState E.freshLaw)).map E.continuationUpdate

theorem admittedGroup_continuationKernel_markov (E : AdmittedGroup Ω A N n T Λ J) :
    IsMarkovKernel E.continuationKernel :=
  Kernel.IsMarkovKernel.map _ (admittedGroup_continuation_measurable E)

theorem admittedGroup_continuationKernel_apply (E : AdmittedGroup Ω A N n T Λ J)
    (r : E.ReplayState) :
    E.continuationKernel r = E.freshLaw.map (fun w ↦ E.continuationUpdate (r, w)) := by
  rw [AdmittedGroup.continuationKernel,
    Kernel.map_apply _ (admittedGroup_continuation_measurable E), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (admittedGroup_continuation_measurable E) measurable_prodMk_left]
  rfl

/-- Full native restart: the conditional law given the entire stopped
past depends only on the computed retained state. Both stopped-state
measurability and source-driven native identification are proved above,
and neither appears as a premise. An arbitrary encounter's stopping-time
property is the declared instrument hold; native deadline stops are proved. -/
theorem admittedGroup_restart_kernel (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (f : E.Continuation → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (E.actualContinuation τ ω)) E.ground.μ) :
    IsMarkovKernel E.continuationKernel ∧
      E.ground.μ[fun ω ↦ f (E.actualContinuation τ ω) | hτ.measurableSpace] =ᵐ[E.ground.μ]
        fun ω ↦ ∫ y, f y ∂E.continuationKernel (E.sourceState τ ω) := by
  have := E.ground.probability
  have he := (admittedGroup_continuation_identification E τ).fun_comp f
  have hu := admittedGroup_continuation_measurable E
  have hc := E.world.sourceLaw.condExp_continuousFuture E.completed hτ
    (admittedGroup_sourceState_measurable E hτ) (hf.comp hu) (hi.congr he)
  refine ⟨admittedGroup_continuationKernel_markov E,
    (condExp_congr_ae he).trans (hc.trans ?_)⟩
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only [Function.comp_def]
  rw [admittedGroup_continuationKernel_apply]
  exact (integral_map (hu.comp measurable_prodMk_left).aemeasurable
    hf.aestronglyMeasurable).symm

end
end MindFormal
