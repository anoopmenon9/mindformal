import MindFormal.Run.HomogeneousSplice
set_option linter.style.header false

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

/-- Install a homogeneous world in the existing admitted heterogeneous
group. The constructor retains the members' own sources and ordinary floor. -/
abbrev group (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a)) :
    AdmittedGroup Ω A N n T Λ J := ⟨I, admission, constant, G, complete, W.world, start⟩

variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start

/-- The class's original current memory, computed on closed native V
prefixes. Neither the entering preparation nor the prefixes are state fields. -/
def currentMemory (τ : Ω → ℝ≥0) (ω : Ω) : W.world.Memory :=
  W.advance (W.world.initial ω) (W.world.sources ω) (τ ω)
    (fun a ↦ ((((E).data.globalData ω).toFinite (τ ω)).history (a,false)).val)

/-- Every class member's actual memory is measurable in the whole stopped
past. Source-prefix causality removes future source values from its formula. -/
theorem currentMemory_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (W.currentMemory admission constant complete start τ) := by
  have hs := admittedGroup_sourceState_measurable E hτ
  let f : (E).ReplayState → W.world.Memory := fun r ↦
    W.advance r.1.2.2.1 r.1.2.2.2 r.1.1 (fun a ↦ (r.2.2 (a,false)).val)
  have hf : Measurable f := by
    apply W.advance_joint.comp (f := fun r : (E).ReplayState ↦
      ((r.1.2.2, fun a ↦ r.2.2 (a,false)), r.1.1))
    exact (measurable_fst.snd.snd.prodMk (Measurable.of_eval (fun a ↦
      (measurable_pi_apply (a,false)).comp measurable_snd.snd))).prodMk measurable_fst.fst
  have he : W.currentMemory admission constant complete start τ = f ∘ (E).sourceState τ := by
    funext ω
    exact (W.source_prefix _ _ _ _).symm
  rw [he]
  exact hf.comp hs

/-- Current physical arrays, unfinished pulse, both releases and memory
of the original group, with no replay coordinates. -/
def currentState (τ : Ω → ℝ≥0) (ω : Ω) : CurrentGroupState A N n T Λ W.world.Memory :=
  ((E).currentMinds τ ω, W.currentMemory admission constant complete start τ ω)

theorem currentState_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (W.currentState admission constant complete start τ) :=
  (admitted_currentMinds_measurable E hτ).prodMk
    (W.currentMemory_measurable admission constant complete start hτ)

/-- The existing segment solver with the homogeneous world's computed
memory update. No transition or continuation certificate is supplied. -/
def program (H : ℝ≥0) := (E).currentSegment H (W.segmentAdvance H)
  (W.segmentAdvance_measurable H)

/-- Read the cut state from a finite realization of the original solver.
This intermediate definition uses the closed native prefix of that solver. -/
def cutState (p : (E).ReplayInput) (L : ℝ≥0) (c : HorizonTime (L : ℝ)) :
    CurrentGroupState A N n T Λ W.world.Memory :=
  let D := ((E).replayData p).toFinite L
  ((fun a ↦ (D.path a c,
    (D.exogenousResidual c).pulseRemaining a,
    fun b ↦ (D.exogenousResidual c).releaseRemaining (a,b))),
    W.advance p.2.1 p.2.2 ⟨c, c.property.1⟩
      (fun a ↦ nativeActionHistory ((D.observe D.path (a,false)).closedPrefix c c.property.2)))

omit [Fintype A] [Nonempty A] in
set_option backward.isDefEq.respectTransparency false in
/-- Recentring the actual constant loading commutes with taking its
source increments, for every continuous source realization and cut. -/
theorem cut_driver (p : (E).ReplayInput) (L : ℝ≥0) (c : HorizonTime (L : ℝ)) (a : A) :
    let D := ((E).replayData p).toFinite L
    let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
    shiftDriver c (D.member a).driver =
      (W.program admission constant complete start H).driver
        (fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (p.2.2 j)) a := by
  ext t i
  change (∑ j, (constant a).matrix i j *
      (p.2.2 (.inl j) ⟨c + t, _⟩ - p.2.2 (.inl j) 0)) -
    (∑ j, (constant a).matrix i j *
      (p.2.2 (.inl j) ⟨c, _⟩ - p.2.2 (.inl j) 0)) =
    ∑ j, (constant a).matrix i j *
      ((p.2.2 (.inl j) (⟨c, _⟩ + ⟨t, _⟩) - p.2.2 (.inl j) ⟨c, _⟩) -
       (p.2.2 (.inl j) (⟨c, _⟩ + 0) - p.2.2 (.inl j) ⟨c, _⟩))
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hct : (⟨(c : ℝ), c.property.1⟩ : ℝ≥0) + ⟨(t : ℝ), t.property.1⟩ =
      ⟨(c : ℝ) + t, add_nonneg c.property.1 t.property.1⟩ := rfl
  rw [hct, add_zero]
  ring

/-- The original finite continuation satisfies the existing current-state
segment equations and both native clock rules. Input agreement is proved
only inside the elapsed interval, so a cut-time act needs no special input
continuity assumption. Every history and path here is constructed. -/
theorem cut_solution (p : (E).ReplayInput) (L : ℝ≥0) (c : HorizonTime (L : ℝ)) :
    let D := ((E).replayData p).toFinite L
    let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
    let P := W.program admission constant complete start H
    let s := W.cutState admission constant complete start p L c
    ResidualGroupSolution (P.residual
      (s, fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (p.2.2 j)))
      (fun a ↦ shiftPath c (D.path a)) (D.futureHistories c) := by
  dsimp only
  let D := ((E).replayData p).toFinite L
  let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
  let P := W.program admission constant complete start H
  let s := W.cutState admission constant complete start p L c
  let w := fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (p.2.2 j)
  let R := P.residual (s,w)
  change ResidualGroupSolution R _ _
  refine ⟨fun a ↦ ?_, fun d ↦ physical_group_future_records D c d⟩
  have hx := (physical_group_exogenous_shift_solution D c).1 a
  have hd := W.cut_driver admission constant complete start p L c a
  change shiftDriver c (D.member a).driver = (R.equations.member a).driver at hd
  change PhysicalFixedSolution _ (R.equations.member a).data _ _
    (R.equations.member a).start.val (shiftDriver c (D.member a).driver)
      (physicalPathValue (shiftPath c (D.path a))) at hx
  rw [hd] at hx
  apply physicalSolution_data_open_transfer H.coe_nonneg (R.equations.member a).data
    _ _ (R.input (D.futureHistories c) a) (R.pulse (D.futureHistories c) a)
    ?_ (fun _ _ ↦ rfl) _ _ _ hx
  intro t ht
  rw [ResidualGroupData.input, ResidualGroupData.input,
    physical_group_input, physical_group_input]
  simp only [max_eq_left ht.1.le]
  change W.world.program p.2.1 p.2.2 (c + max t 0)
      (fun b ↦ actionPast (c + max t 0) (joinHistory c
        (nativeActionHistory ((D.observe D.path (b,false)).closedPrefix c c.property.2))
        (positiveHistory (actionPast t (D.futureHistories c (b,false)).val)))) a =
    W.world.program s.2 w t (fun b ↦ actionPast t (D.futureHistories c (b,false)).val) a
  rw [max_eq_left ht.1.le]
  have he : (fun b ↦ actionPast (c + t) (joinHistory c
        (nativeActionHistory ((D.observe D.path (b,false)).closedPrefix c c.property.2))
        (positiveHistory (actionPast t (D.futureHistories c (b,false)).val)))) =
      (fun b ↦ actionPast (c + t) (joinHistory c
        (nativeActionHistory ((D.observe D.path (b,false)).closedPrefix c c.property.2))
        (D.futureHistories c (b,false)).val)) := by
    funext b
    rw [positiveHistory_past (D.futureHistories c (b,false)).property, joinHistory_past]
    rw [show positiveHistory (D.futureHistories c (b,false)).val =
        (D.futureHistories c (b,false)).val from
      native_positive_future (D.observe D.path (b,false)) c c.property.1 c.property.2
        (fun _ ↦ by fun_prop) (D.futureSchedule c (b,false))]
  rw [he]
  exact congrFun (W.program_strict_join p.2.1 p.2.2 ⟨c, c.property.1⟩
    ⟨t, ht.1.le⟩ ht.1 _ _
      (fun b ↦ native_cutValid (D.observe D.path (b,false)) c c.property.1 c.property.2
        (fun _ ↦ by fun_prop) (D.futureSchedule c (b,false)))) a

/-- Coupled uniqueness identifies the entire continued physical path and
both reindexed native records with the existing segment, for every member
of the homogeneous world class and every source realization. -/
theorem cut_continuation (p : (E).ReplayInput) (L : ℝ≥0) (c : HorizonTime (L : ℝ)) :
    let D := ((E).replayData p).toFinite L
    let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
    let P := W.program admission constant complete start H
    let R := P.residual (W.cutState admission constant complete start p L c,
      fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (p.2.2 j))
    D.futureHistories c = R.history ∧ (fun a ↦ shiftPath c (D.path a)) = R.path :=
  residual_group_unique _ _ _ (W.cut_solution admission constant complete start p L c)

end HomogeneousGroupWorld
end
end MindFormal
