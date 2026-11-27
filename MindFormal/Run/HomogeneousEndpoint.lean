import MindFormal.Run.HomogeneousRestart
import MindFormal.Run.ResidualClockSplice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start

/-- Read the full endpoint of a source-driven original run. This uses the
original solver, including both native records, to compute current durations. -/
def endpoint (p : (E).ReplayInput) (L : ℝ≥0) :
    CurrentGroupState A N n T Λ W.world.Memory :=
  let D := ((E).replayData p).toFinite L
  ((fun a ↦ (D.path a ⟨L, L.coe_nonneg, le_rfl⟩,
    remainingPulse L ((I a).pause true) 0 (D.history (a,true)).val,
    fun b ↦ remainingRelease L ((I a).pause b) 0 (D.history (a,b)).val)),
    W.advance p.2.1 p.2.2 L (fun a ↦ (D.history (a,false)).val))

/-- Every current coordinate at the end of a continued original run is
the computed segment update: physical arrays, old and new pulses, both
refractory clocks, and world memory. The native records are not assumed equal. -/
theorem cut_update (p : (E).ReplayInput) (L : ℝ≥0) (c : HorizonTime (L : ℝ)) :
    let H : ℝ≥0 := ⟨L-c, sub_nonneg.mpr c.property.2⟩
    (W.program admission constant complete start H).update
      (W.cutState admission constant complete start p L c,
        fun j ↦ SourceReplay.shifted ⟨c,c.property.1⟩ (p.2.2 j)) =
      W.endpoint admission constant complete start p L := by
  let D := ((E).replayData p).toFinite L
  let H : ℝ≥0 := ⟨L-c, sub_nonneg.mpr c.property.2⟩
  let P := W.program admission constant complete start H
  let s := W.cutState admission constant complete start p L c
  let w := fun j ↦ SourceReplay.shifted ⟨c,c.property.1⟩ (p.2.2 j)
  have he := W.cut_continuation admission constant complete start p L c
  change D.futureHistories c = (P.residual (s,w)).history ∧
    (fun a ↦ shiftPath c (D.path a)) = (P.residual (s,w)).path at he
  change P.update (s,w) = W.endpoint admission constant complete start p L
  unfold CurrentSegmentProgram.update
  rw [← he.1, ← he.2]
  apply Prod.ext
  · funext a
    apply Prod.ext
    · change D.path a (shiftTime c _) = D.path a ⟨L, L.coe_nonneg, le_rfl⟩
      congr 1
      apply Subtype.ext
      change (c : ℝ) + ((L : ℝ) - c) = L
      ring
    · apply Prod.ext
      · have hh : (D.history (a,true)).val = nativeActionHistory (D.observe D.path (a,true)) :=
          (physical_group_solution D a).2 true
        change remainingPulse (L-c) ((I a).pause true)
          (remainingPulse c ((I a).pause true) 0
            (nativeActionHistory ((D.observe D.path (a,true)).closedPrefix c c.property.2)))
          (nativeActionHistory (D.futureSchedule c (a,true))) =
          remainingPulse L ((I a).pause true) 0 (D.history (a,true)).val
        rw [hh]
        exact (remainingPulse_splice (D.observe D.path (a,true)) c c.property.1 c.property.2
          (fun _ ↦ by fun_prop) (D.futureSchedule c (a,true))).symm
      · funext b
        have hh : (D.history (a,b)).val = nativeActionHistory (D.observe D.path (a,b)) :=
          (physical_group_solution D a).2 b
        change remainingRelease (L-c) ((I a).pause b)
          (remainingRelease c ((I a).pause b) 0
            (nativeActionHistory ((D.observe D.path (a,b)).closedPrefix c c.property.2)))
          (nativeActionHistory (D.futureSchedule c (a,b))) =
          remainingRelease L ((I a).pause b) 0 (D.history (a,b)).val
        rw [hh]
        exact (remainingRelease_splice (D.observe D.path (a,b)) c c.property.1 c.property.2
          (fun _ ↦ by fun_prop) (D.futureSchedule c (a,b))).symm
  · have hm := W.compose p.2.1 p.2.2 ⟨c,c.property.1⟩ H
      (fun a ↦ nativeActionHistory ((D.observe D.path (a,false)).closedPrefix c c.property.2))
      (fun a ↦ (D.futureHistories c (a,false)).val)
      (fun a ↦ native_cutValid (D.observe D.path (a,false)) c c.property.1 c.property.2
        (fun _ ↦ by fun_prop) (D.futureSchedule c (a,false)))
    have htime : @HAdd.hAdd ℝ≥0 ℝ≥0 ℝ≥0 inferInstance ⟨c,c.property.1⟩ H = L := by
      apply NNReal.eq
      change (c : ℝ) + ((L : ℝ)-c) = L
      ring
    rw [htime] at hm
    refine hm.symm.trans ?_
    congr 1
    funext a
    exact (native_joinHistory (D.observe D.path (a,false)) c c.property.1 c.property.2
      (fun _ ↦ by fun_prop) (D.futureSchedule c (a,false))).trans
        ((physical_group_solution D a).2 false).symm

/-- The source-driven endpoint is the original current state, including
the two decoded releases. This identity holds on the group's own sources. -/
theorem endpoint_actual (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      W.endpoint admission constant complete start
        (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω) (τ ω) =
      W.currentState admission constant complete start τ ω := by
  filter_upwards [admittedGroup_replay_data E] with ω he
  unfold endpoint
  rw [he]
  let D := (E).data.globalData ω
  apply Prod.ext
  · funext a
    apply Prod.ext
    · exact (physicalGroupGlobal_path_eq D (τ ω) (τ ω) le_rfl a).symm
    · apply Prod.ext
      · rfl
      · funext b
        have hh : ((D.toFinite (τ ω)).history (a,b)).val =
            nativeActionHistory ((D.toFinite (τ ω)).observe (D.toFinite (τ ω)).path (a,b)) :=
          (physical_group_solution (D.toFinite (τ ω)) a).2 b
        have hr := native_next_release_nonneg
          ((D.toFinite (τ ω)).observe (D.toFinite (τ ω)).path (a,b))
        rw [← release_native, ← hh] at hr
        change 0 ≤ release ((I a).pause b)
          ((((E).data.globalData ω).toFinite (τ ω)).history (a,b)).val at hr
        change remainingRelease (τ ω) ((I a).pause b) 0 _ =
          (release ((I a).pause b) _ - τ ω).toNNReal
        unfold remainingRelease
        simp only [NNReal.coe_zero]
        rw [max_eq_right hr]
  · rfl

/-- Current-state restart for the original interacting group, at every
finite sample-dependent cut. Every coordinate of the existing segment
update is identified on the original own-noise probability space. -/
theorem update_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    W.currentState admission constant complete start (fun ω ↦ τ ω + H) =ᵐ[G.μ]
      fun ω ↦ (W.program admission constant complete start H).update
        (W.currentState admission constant complete start τ ω,
          BrownianFiltration.continuousFuture
            (Sum.elim G.brownian W.world.privateSource) τ ω) := by
  filter_upwards [W.cutState_actual admission constant complete start τ (fun ω ↦ τ ω + H)
    (fun ω ↦ le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ H from bot_le)),
    W.endpoint_actual admission constant complete start (fun ω ↦ τ ω + H)] with ω hs he
  let p : (E).ReplayInput :=
    (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω)
  let c : HorizonTime ((τ ω + H : ℝ≥0) : ℝ) :=
    ⟨τ ω, (τ ω).coe_nonneg, by simp only [NNReal.coe_add]; linarith [H.coe_nonneg]⟩
  have hu := W.cut_update admission constant complete start p (τ ω + H) c
  have hsize : (⟨((τ ω + H : ℝ≥0) : ℝ) - c, sub_nonneg.mpr c.property.2⟩ : ℝ≥0) = H := by
    apply NNReal.eq
    change (τ ω : ℝ) + H - τ ω = H
    ring
  dsimp only at hu
  rw [hsize, hs, he] at hu
  exact hu.symm

/-- The conditional distribution of the actual next current state given
the entire stopped past is the constructed segment kernel. The only
instrument hold is a finite stopping cut; source independence is proved. -/
theorem restart_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (f : CurrentGroupState A N n T Λ W.world.Memory → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (W.currentState admission constant complete start
      (fun ω ↦ τ ω + H) ω)) G.μ) :
    G.μ[fun ω ↦ f (W.currentState admission constant complete start
      (fun ω ↦ τ ω + H) ω) | hτ.measurableSpace] =ᵐ[G.μ]
      fun ω ↦ ∫ y, f y ∂(W.program admission constant complete start H).kernel (E).freshLaw
        (W.currentState admission constant complete start τ ω) := by
  have := G.probability
  have : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E
  have he := (W.update_actual admission constant complete start τ H).fun_comp f
  have hu := (W.program admission constant complete start H).update_measurable
  have hc := W.world.sourceLaw.condExp_continuousFuture complete hτ
    (W.currentState_measurable admission constant complete start hτ)
    (hf.comp hu) (hi.congr he)
  refine (condExp_congr_ae he).trans (hc.trans ?_)
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only [Function.comp_def]
  rw [CurrentSegmentProgram.kernel_apply]
  exact (integral_map (hu.comp measurable_prodMk_left).aemeasurable
    hf.aestronglyMeasurable).symm

end HomogeneousGroupWorld
end
end MindFormal
