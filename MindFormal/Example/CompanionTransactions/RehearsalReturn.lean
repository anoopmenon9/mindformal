import MindFormal.Example.A678PracticeCounters.Witness

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.RehearsalReturn
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
open A678PracticeCounters

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : Native 2 hB} {L : r.Regulator} {ω : Ω}

theorem input_after_practice (h : Outcome L ω) :
    (actual L).input 0 ω () 1 = 1 ∧
      (actual L).input (1/2) ω () 1 = 1 + (small : ℝ) := by
  have h0 := congrFun (congrFun (r.rawInput_horizon
    (t := 0) (H := 5/2) (by norm_num) ω) ()) (1 : Fin 2)
  have h1 := congrFun (congrFun (r.rawInput_horizon
    (t := 1/2) (H := 5/2) (by exact_mod_cast (show (1/2:ℝ) ≤ 5/2 by norm_num)) ω) ()) (1 : Fin 2)
  have hr : (r.records (5/2) ω () false).val.val 0 = (0,Sum.inl 0) := h.records.1
  constructor
  · change r.rawInput 0 ω () 1 = _
    rw [h0]
    change returned 2 (actionPast 0 (r.records (5/2) ω () false).val) 1 = _
    norm_num [returned, actionPast, hr,
      emptyActionSlot, base]
  · change r.rawInput (1/2) ω () 1 = _
    rw [h1]
    change returned 2 (actionPast (1/2) (r.records (5/2) ω () false).val) 1 = _
    norm_num [returned, actionPast, hr, base]

theorem focus_at_start (h : Outcome L ω) :
    ((actual L).nativeSearch (5/2) ω () true 0).event = some (0,0) := by
  have hs : r.path () 0 ω = start 2 := by
    simpa only [stateAt, actual, complete, A617Judgment.PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed, Real.toNNReal_zero] using h.initial
  have hrel : (actual L).nativeRelease (5/2) ω () true 0 = 0 := by
    unfold ObservedContinuation.nativeRelease
    rw [(actual L).nativeSchedule (5/2) ω () true |>.initial_release]
    change max 0 (0 : ℝ) = 0
    norm_num
  have hguard (i : Fin 2) : (actual L).nativeGuard (5/2) ω () true 0 i =
      min ((initialActivity 2 i : ℝ)) ((initialActivity 2 i : ℝ) - 1/2) := by
    unfold ObservedContinuation.nativeGuard
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ (by norm_num)]
    norm_num [actual, complete, A617Judgment.PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed, primitive,
      mind, RationalMind.toInstance, data, PhysicalNativeReads.guards,
      physicalReadState, processPath, retractPath, physicalRetract, hs,
      start, mindActivity, RationalMind.readMap, linearRead_apply]
    fin_cases i <;> norm_num [initialActivity]
  have hscore (i : Fin 2) : (actual L).nativeScore (5/2) ω () true 0 i =
      (initialActivity 2 i : ℝ) := by
    unfold ObservedContinuation.nativeScore
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ (by norm_num)]
    norm_num [actual, complete, A617Judgment.PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed, primitive,
      mind, RationalMind.toInstance, data, PhysicalNativeReads.scores,
      physicalReadState, processPath, retractPath, physicalRetract, hs,
      start, mindActivity, RationalMind.readMap, linearRead_apply]
    fin_cases i <;> norm_num [initialActivity]
  apply RetellingSeparation.event_at_release _ hrel (by norm_num) 0
  · rw [hguard]
    norm_num [initialActivity]
  · intro i hi _
    fin_cases i
    · exact False.elim (hi rfl)
    · rw [hscore, hscore]
      norm_num [initialActivity]

theorem reward_after_practice (h : Outcome L ω) :
    (mind 2).drift.reward ((actual L).input 0 ω ()) 0 = 1 ∧
      (mind 2).drift.reward ((actual L).input (1/2) ω ()) 0 = 1 + (small : ℝ) := by
  have hr (u : Fin 2 → ℝ) : (mind 2).drift.reward u 0 = u 1 := by
    change (∑ i : {i : Fin 2 // i ∈ (data 2).primary},
      ((data 2).delivery 0 i.val : ℝ) * u i.val) = u 1
    rw [Finset.sum_coe_sort ((data 2).primary)
      (fun i : Fin 2 ↦ ((data 2).delivery 0 i : ℝ) * u i)]
    norm_num [data, Fin.sum_univ_succ]
  simpa only [hr] using input_after_practice h

variable [ℱ.IsRightContinuous]

/-- A constructed course of native rehearsal/practice changes actual later
primary return with the very same sensed and primary ports. IV starts at
zero, V supplies the strict-past return, and useful support is acquired on
the complete continuing history. The original unit Brownian noise remains
nonzero in every nontrace coordinate. The supplied data are Brownian ground
and its completion, never a run, successful event, pulse or response. -/
theorem exists_return_change
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native 2 hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1/1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5/2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      (mind 2).sensed = Finset.univ ∧ (mind 2).primary = Finset.univ ∧
      ∀ ω ∈ good, Outcome L ω ∧
        ((actual L).nativeSearch (5/2) ω () true 0).event = some (0,0) ∧
        (mind 2).drift.reward ((actual L).input 0 ω ()) 0 = 1 ∧
        (mind 2).drift.reward ((actual L).input (1/2) ω ()) 0 = 1 + (small : ℝ) ∧
        (mind 2).drift.reward ((actual L).input 0 ω ()) 0 <
          (mind 2).drift.reward ((actual L).input (1/2) ω ()) 0 := by
  obtain ⟨r,L,good,hm,hp,hb,ho⟩ := exists_counter (hB := hB) 2 hnull
  refine ⟨r,L,good,hm,hp,hb,rfl,rfl,fun ω hω ↦ ?_⟩
  have h := ho ω hω
  have hr := reward_after_practice h
  refine ⟨h,focus_at_start h,hr.1,hr.2,?_⟩
  rw [hr.1,hr.2]
  norm_num [small]

end
end MindFormal.CompanionTransactions.RehearsalReturn
