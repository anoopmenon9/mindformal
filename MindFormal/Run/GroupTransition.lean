import MindFormal.Run.GroupRestartKernel
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- The state computed at an arbitrary time of a replayed native run. -/
def AdmittedGroup.snapshot (E : AdmittedGroup Ω A N n T Λ J)
    (p : E.ReplayInput × ℝ≥0) : E.ReplayState :=
  ((p.2, (p.1.1, p.1.2.1, fun j ↦ SourceReplay.stopped p.2 (p.1.2.2 j))),
    (fun a ↦ (E.replayData p.1).path a p.2), (E.replayData p.1).toFinite p.2 |>.history)

attribute [local irreducible] AdmittedGroup.replayData AdmittedGroup.resumeInput
  PhysicalGroupGlobalData.path PhysicalGroupGlobalData.toFinite PhysicalGroupGlobalData.input

theorem admittedGroup_snapshot_measurable (E : AdmittedGroup Ω A N n T Λ J) :
    Measurable E.snapshot := by
  have hw : Measurable (fun p : E.ReplayInput × ℝ≥0 ↦
      fun j ↦ SourceReplay.stopped p.2 (p.1.2.2 j)) :=
    Measurable.of_eval fun j ↦ SourceReplay.measurable_stopped.comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst.snd.snd))
  exact (measurable_snd.prodMk
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hw))).prodMk
      ((admittedGroup_replay_state_joint E).prodMk (admittedGroup_replay_history_joint E))

/-- A declared encounter instrument reads the entering state and the full
native continuation, returning a finite relative time. Its measurability is
instrument data; its stopping property is needed when restarting again.
This is a schedule, not a supplied transition or native continuation. -/
abbrev AdmittedGroup.EncounterRule (E : AdmittedGroup Ω A N n T Λ J) :=
  E.ReplayState × E.Continuation → ℝ≥0

def AdmittedGroup.nextTime (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  τ ω + δ (E.sourceState τ ω, E.actualContinuation τ ω)

/-- The next retained state is computed by the same native solver and the
declared instrument. No next-state law is supplied. -/
def AdmittedGroup.nextUpdate (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (p : E.ReplayState × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) :
    E.ReplayState :=
  E.snapshot (E.resumeInput p, p.1.1.1 + δ (p.1, E.continuationUpdate p))

theorem admittedGroup_nextUpdate_measurable (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (hδ : Measurable δ) : Measurable (E.nextUpdate δ) := by
  exact (admittedGroup_snapshot_measurable E).comp
    ((admittedGroup_resumeInput_measurable E).prodMk
      (measurable_fst.fst.fst.add
        (hδ.comp (measurable_fst.prodMk (admittedGroup_continuation_measurable E)))))

/-- Simultaneous equality with the actual next state. It includes all
retained source pasts, physical states, and both native histories. -/
theorem admittedGroup_nextUpdate_identification (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (τ : Ω → ℝ≥0) :
    E.sourceState (E.nextTime δ τ) =ᵐ[E.ground.μ] fun ω ↦
      E.nextUpdate δ (E.sourceState τ ω,
        BrownianFiltration.continuousFuture
          (Sum.elim E.ground.brownian E.world.privateSource) τ ω) := by
  filter_upwards [admittedGroup_resume_data E τ,
    admittedGroup_continuation_identification E τ] with ω hd hc
  unfold AdmittedGroup.nextUpdate AdmittedGroup.snapshot
  rw [hd, admittedGroup_resumeInput_eq, ← hc]
  rfl

def AdmittedGroup.encounterTransition (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) : Kernel E.ReplayState E.ReplayState :=
  ((Kernel.id : Kernel E.ReplayState E.ReplayState).prod
    (Kernel.const E.ReplayState E.freshLaw)).map (E.nextUpdate δ)

theorem admittedGroup_encounterTransition_markov (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (hδ : Measurable δ) : IsMarkovKernel (E.encounterTransition δ) :=
  Kernel.IsMarkovKernel.map _ (admittedGroup_nextUpdate_measurable E δ hδ)

theorem admittedGroup_encounterTransition_apply (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (hδ : Measurable δ) (r : E.ReplayState) :
    E.encounterTransition δ r = E.freshLaw.map (fun w ↦ E.nextUpdate δ (r, w)) := by
  rw [AdmittedGroup.encounterTransition,
    Kernel.map_apply _ (admittedGroup_nextUpdate_measurable E δ hδ), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (admittedGroup_nextUpdate_measurable E δ hδ) measurable_prodMk_left]
  rfl

/-- The actual encounter-to-encounter conditional law, given the entire
stopped past, is the constructed kernel on retained state. To iterate at
the next encounter, its declared instrument must give another stopping time;
no such property is asserted for an arbitrary measurable look-ahead rule. -/
theorem admittedGroup_encounterTransition_condExp (E : AdmittedGroup Ω A N n T Λ J)
    (δ : E.EncounterRule) (hδ : Measurable δ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (f : E.ReplayState → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (E.sourceState (E.nextTime δ τ) ω)) E.ground.μ) :
    E.ground.μ[fun ω ↦ f (E.sourceState (E.nextTime δ τ) ω) | hτ.measurableSpace] =ᵐ[E.ground.μ]
      fun ω ↦ ∫ r, f r ∂E.encounterTransition δ (E.sourceState τ ω) := by
  have := E.ground.probability
  have he := (admittedGroup_nextUpdate_identification E δ τ).fun_comp f
  have hu := admittedGroup_nextUpdate_measurable E δ hδ
  have hc := E.world.sourceLaw.condExp_continuousFuture E.completed hτ
    (admittedGroup_sourceState_measurable E hτ) (hf.comp hu) (hi.congr he)
  refine (condExp_congr_ae he).trans (hc.trans ?_)
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only [Function.comp_def]
  rw [admittedGroup_encounterTransition_apply E δ hδ]
  exact (integral_map (hu.comp measurable_prodMk_left).aemeasurable
    hf.aestronglyMeasurable).symm

/-- A fixed positive encounter duration is a valid declared deadline
schedule. All native events and private memory evolution still occur within
the interval; this corner addresses schedules, not a deterministic run. -/
theorem admittedGroup_deadlineTransition (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0) :
    IsMarkovKernel (E.encounterTransition (fun _ ↦ H)) :=
  admittedGroup_encounterTransition_markov E _ measurable_const

/-- A finite deadline after any stopping encounter is itself a stopping
time. Thus the constructed deadline transition can be iterated. -/
theorem admittedGroup_nextTime_deadline_stopping (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    IsStoppingTime E.ground.filtration
      (fun ω ↦ (E.nextTime (fun _ ↦ H) τ ω : WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[E.ground.filtration t] {ω | ((τ ω + H : ℝ≥0) : WithTop ℝ≥0) ≤ t}
  simp only [WithTop.coe_le_coe]
  by_cases ht : H ≤ t
  · have he : {ω | τ ω + H ≤ t} = {ω | (τ ω : WithTop ℝ≥0) ≤ ↑(t - H)} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      exact (le_tsub_iff_right ht).symm
    rw [he]
    exact E.ground.filtration.mono tsub_le_self _ (hτ (t - H))
  · have he : {ω | τ ω + H ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ ht ((le_add_left (le_refl H)).trans h)
    rw [he]
    exact @MeasurableSet.empty Ω (E.ground.filtration t)

end
end MindFormal
