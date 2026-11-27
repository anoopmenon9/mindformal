import MindFormal.Run.GroupReplayRecords
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- A sufficient replay state, with original preparation, world/source
memory, current physical states and both native histories. Absolute time is
retained for a general time-dependent world. This is a restart state; a
stationary representation must remove any deterministic growing clock. -/
abbrev AdmittedGroup.ReplayState (E : AdmittedGroup Ω A N n T Λ J) :=
  (ℝ≥0 × E.ReplayInput) ×
    ((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)

/-- Every retained component is computed from the actual group and world.
The source history is held constant after the encounter, not a future draw. -/
def AdmittedGroup.sourceState (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) : E.ReplayState :=
  ((τ ω, (fun a ↦ (E.start a).state ω, E.world.initial ω,
    fun j ↦ SourceReplay.stopped (τ ω) (E.world.sources ω j))),
      (fun a ↦ (E.data.globalData ω).path a (τ ω)),
        ((E.data.globalData ω).toFinite (τ ω)).history)

/-- Full source/world memory, all physical states and both native record
prefixes are measurable at the encounter. No `hretained` premise remains. -/
theorem admittedGroup_sourceState_measurable (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (E.sourceState τ) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have h0 : E.ground.filtration 0 ≤ hτ.measurableSpace :=
    hτ.le_measurableSpace_of_const_le (fun _ ↦ bot_le)
  have hm := E.world.initial_measurable.mono h0 le_rfl
  have hw := E.world.sourceLaw.stoppedSources_measurable E.completed hτ
  have hs a : Measurable[hτ.measurableSpace] (fun ω ↦ (E.start a).state ω) :=
    ((E.start a).measurable.mono h0 le_rfl).subtype_mk
  have hx := admittedGroup_stopped_state E hτ
  have hh := admittedGroup_stopped_history E hτ
  let X := E.sourceState τ
  change Measurable[hτ.measurableSpace] X
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact (ht.prodMk ((Measurable.of_eval hs).prodMk (hm.prodMk hw))).prodMk (hx.prodMk hh)

/-- Reconstruct the solver's inputs by adjoining fresh sources to their
stopped past. The old preparation is replayed; native clocks are never reset. -/
def AdmittedGroup.resumeInput (E : AdmittedGroup Ω A N n T Λ J)
    (p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) : E.ReplayInput :=
  (p.1.1.2.1, p.1.1.2.2.1,
    fun j ↦ SourceReplay.splice p.1.1.1 (p.1.1.2.2.2 j) (p.2 j))

omit [Fintype A] [Nonempty A] in
theorem admittedGroup_resumeInput_measurable (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable E.resumeInput := by
  refine measurable_fst.fst.snd.fst.prodMk
    (measurable_fst.fst.snd.snd.fst.prodMk (Measurable.of_eval fun j ↦ ?_))
  have hp : Measurable (fun p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ)) ↦
      (p.1.1.1, p.1.1.2.2.2 j, p.2 j)) :=
    measurable_fst.fst.fst.prodMk
      (((measurable_pi_apply j).comp measurable_fst.fst.snd.snd.snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  exact SourceReplay.measurable_splice.comp hp

/-- On actual fresh sources the reconstructed inputs are exactly the
original inputs, for every realization, not merely almost surely. -/
theorem admittedGroup_resumeInput_eq (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) (ω : Ω) :
    E.resumeInput (E.sourceState τ ω,
      BrownianFiltration.continuousFuture
        (Sum.elim E.ground.brownian E.world.privateSource) τ ω) =
      (fun a ↦ (E.start a).state ω, E.world.initial ω, E.world.sources ω) := by
  change (_, _, _) = (_, _, _)
  congr 2
  funext j
  exact SourceReplay.splice_stopped_shifted (τ ω) (E.world.sources ω j)

/-- The entire original group data are reconstructed from its stopped
state and fresh member/world sources. Equality includes the primitive world,
every continuous driver and both original native rules. -/
theorem admittedGroup_resume_data (E : AdmittedGroup Ω A N n T Λ J)
    (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ,
      E.replayData (E.resumeInput (E.sourceState τ ω,
        BrownianFiltration.continuousFuture
          (Sum.elim E.ground.brownian E.world.privateSource) τ ω)) =
        E.data.globalData ω := by
  simpa only [admittedGroup_resumeInput_eq] using admittedGroup_replay_data E

end
end MindFormal
