import MindFormal.Run.GroupRestartKernel
import MindFormal.Run.GroupReplayClocks

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- The retained state already contains absolute time, declared starts,
world memory, stopped original/private sources, full physical state and
both timed records. This expansion also stores their decoded current
releases and binary focus pulses. The causal world program and its original
conditional innovation law are fixed by E, not replaced by an assumed kernel. -/
abbrev FullNativeHistory (E : AdmittedGroup Ω A N n T Λ J) :=
  E.ReplayState × ((A × Bool → ℝ) × ((a : A) → Fin (N a) → ℝ))

def fullNativeHistory (E : AdmittedGroup Ω A N n T Λ J) (r : E.ReplayState) :
    FullNativeHistory E := (r,E.retainedRelease r,E.retainedPulse r)

def FullHistorySufficient (E : AdmittedGroup Ω A N n T Λ J) : Prop :=
  ∃ K : Kernel (FullNativeHistory E) E.Continuation, IsMarkovKernel K ∧
    ∀ (τ : Ω → ℝ≥0)
      (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))),
      Measurable[hτ.measurableSpace] (fun ω ↦ fullNativeHistory E (E.sourceState τ ω)) ∧
      ∀ (f : E.Continuation → ℝ), Measurable f →
        Integrable (fun ω ↦ f (E.actualContinuation τ ω)) E.ground.μ →
        E.ground.μ[fun ω ↦ f (E.actualContinuation τ ω) | hτ.measurableSpace] =ᵐ[E.ground.μ]
          fun ω ↦ ∫ y, f y ∂K (fullNativeHistory E (E.sourceState τ ω))

/-- Complete-history sufficiency at the checked source-program and
constant-additive native hypotheses, with state, both records, decoded
clocks, world memory and stopped innovation information all retained.
The joint native solver and restart identification discharge the law. -/
theorem full_history_sufficient (E : AdmittedGroup Ω A N n T Λ J) :
    FullHistorySufficient E := by
  let _ := admittedGroup_continuationKernel_markov E
  refine ⟨E.continuationKernel.comap Prod.fst measurable_fst,inferInstance,?_⟩
  intro τ hτ
  have hs := admittedGroup_sourceState_measurable E hτ
  have hc := admittedGroup_retainedClocks_measurable E hτ
  refine ⟨hs.prodMk (hc.1.prodMk hc.2),?_⟩
  intro f hf hi
  exact (admittedGroup_restart_kernel E hτ f hf hi).2

end
end MindFormal.A876HistoryRepair
