import MindFormal.Run.GroupSourceState
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- A full continuation read: all continuous physical paths, complete
native prefixes at each relative time, and every received input. -/
abbrev AdmittedGroup.Continuation (_E : AdmittedGroup Ω A N n T Λ J) :=
  (ℝ≥0 → (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) ×
    (ℝ≥0 → FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
      (ℝ≥0 → (a : A) → Fin (N a) → ℝ)

/-- Read a constructed global run on the clock relative to an encounter.
Native prefixes retain their original event times and marks. -/
def PhysicalGroupGlobalData.continuation (G : PhysicalGroupGlobalData A N n T Λ)
    (s : ℝ≥0) :
    (ℝ≥0 → (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) ×
      (ℝ≥0 → FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        (ℝ≥0 → (a : A) → Fin (N a) → ℝ) :=
  ((fun t a ↦ G.path a (s + t)),
    (fun t ↦ (G.toFinite (s + t)).history), fun t ↦ G.input (s + t))

/-- Actual continuation of the original joint run. -/
def AdmittedGroup.actualContinuation (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) : E.Continuation :=
  (E.data.globalData ω).continuation (τ ω)

/-- Continuation constructed from the retained world/group state and
fresh sources. It calls the existing group solver on the reconstructed inputs. -/
def AdmittedGroup.continuationUpdate (E : AdmittedGroup Ω A N n T Λ J)
    (p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) : E.Continuation :=
  (E.replayData (E.resumeInput p)).continuation p.1.1.1

attribute [local irreducible] AdmittedGroup.replayData AdmittedGroup.resumeInput
  PhysicalGroupGlobalData.path PhysicalGroupGlobalData.toFinite PhysicalGroupGlobalData.input

/-- The full source-driven continuation is measurable. This includes
every record and every input, as well as the continuous paths. -/
theorem admittedGroup_continuation_measurable (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable E.continuationUpdate := by
  have hi := admittedGroup_resumeInput_measurable E
  have hstate := admittedGroup_replay_state_joint E
  have hhist := admittedGroup_replay_history_joint E
  have hin := admittedGroup_replay_input_joint E
  have ht (t : ℝ≥0) : Measurable (fun p :
      E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
        (E.resumeInput p, p.1.1.1 + t)) :=
    hi.prodMk (measurable_fst.fst.fst.add_const t)
  have hx : Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      (E.continuationUpdate p).1) := by
    change Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      fun t a ↦ (E.replayData (E.resumeInput p)).path a (p.1.1.1 + t))
    apply Measurable.of_eval
    intro t
    simpa only [Function.comp_def] using hstate.comp (ht t)
  have hh : Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      (E.continuationUpdate p).2.1) := by
    change Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      fun t ↦ ((E.replayData (E.resumeInput p)).toFinite (p.1.1.1 + t)).history)
    apply Measurable.of_eval
    intro t
    simpa only [Function.comp_def] using hhist.comp (ht t)
  have hu : Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      (E.continuationUpdate p).2.2) := by
    change Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      fun t a ↦ (E.replayData (E.resumeInput p)).input (p.1.1.1 + t) a)
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro a
    simpa only [Function.comp_def] using (hin a).comp (ht t)
  exact hx.prodMk (hh.prodMk hu)

/-- The constructed continuation equals the actual group continuation,
simultaneously for all future times, member states, native records and input
coordinates. No continuation representation is a hypothesis. -/
theorem admittedGroup_continuation_identification (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) :
    E.actualContinuation τ =ᵐ[E.ground.μ] fun ω ↦
      E.continuationUpdate (E.sourceState τ ω,
        BrownianFiltration.continuousFuture
          (Sum.elim E.ground.brownian E.world.privateSource) τ ω) := by
  filter_upwards [admittedGroup_resume_data E τ] with ω hω
  exact congrArg (fun G : PhysicalGroupGlobalData A N n T Λ ↦ G.continuation (τ ω)) hω.symm

end
end MindFormal
