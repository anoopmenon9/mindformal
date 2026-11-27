import MindFormal.Run.ResidualGroupUniqueness
import MindFormal.Run.PhysicalGroupHorizon
import MindFormal.Run.ResidualSearchShift
import MindFormal.Run.PhysicalShift
import MindFormal.Run.HistorySplice
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal

/-- Interval extension of a translated continuous path agrees with the
original path at the translated time throughout the remaining horizon. -/
theorem shiftPath_extend {H : ℝ} {X : Type*} [TopologicalSpace X]
    (hH : 0 ≤ H) (c : HorizonTime H) (x : C(HorizonTime H, X))
    (t : ℝ) (ht : t ∈ Icc 0 (H - c)) :
    (shiftPath c x).IccExtend (sub_nonneg.mpr c.property.2) t =
      x.IccExtend hH (c + t) := by
  have hct : (c : ℝ) + t ∈ Icc 0 H :=
    ⟨add_nonneg c.property.1 ht.1, by linarith [ht.2]⟩
  exact (Set.IccExtend_val _ (shiftPath c x) ⟨t, ht⟩).trans
    (Set.IccExtend_val hH x ⟨c + t, hct⟩).symm

variable {A : Type*} {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Translate a world's input on its closed prefix joined to the elapsed
future acts. Cut-time acts belong to the closed prefix. The positive-tail
adapter defines the world on every prescribed chronological future history
and is the identity on actual native futures. No action independence is used. -/
def PhysicalGroupWorld.elapsed (W : PhysicalGroupWorld A H N) (c : HorizonTime H)
    (past : (a : A) → FiniteActionHistory (Fin (N a)))
    (hp : ∀ a, ChronologicalHistory (past a))
    (hpc : ∀ a k i, ((past a).val k).2 = .inl i → ((past a).val k).1 ≤ c) :
    PhysicalGroupWorld A (H - c) N where
  read := fun t h ↦ W.read (c + max t 0)
    (fun a ↦ actionPast (c + max t 0)
      (joinHistory c (past a) (positiveHistory (h a))))
  measurable := by
    intro h hh a
    have hshift : Measurable (fun t : ℝ ↦ (c : ℝ) + max t 0) := by fun_prop
    have hv b := joinHistory_valid (c : ℝ) c.property.1 (past b)
      (positiveHistory (h b)) (hp b) (positiveHistory_valid (hh b)).1
      (hpc b) (positiveHistory_valid (hh b)).2
    have hm := (W.measurable (fun b ↦ joinHistory c (past b) (positiveHistory (h b)))
      hv a).comp hshift
    convert hm using 1
    funext t
    simp only [Function.comp_def, max_self, max_assoc,
      max_eq_left (add_nonneg c.property.1 (le_max_right t 0))]
    congr 1
    funext b
    rw [positiveHistory_past (hh b), joinHistory_past]
  nonnegative := by
    intro h hh a t ht
    have hv b := joinHistory_valid (c : ℝ) c.property.1 (past b)
      (positiveHistory (h b)) (hp b) (positiveHistory_valid (hh b)).1
      (hpc b) (positiveHistory_valid (hh b)).2
    have he : (fun b ↦ actionPast (c + t)
        (joinHistory c (past b) (positiveHistory (actionPast t (h b))))) =
        (fun b ↦ actionPast (c + t) (joinHistory c (past b) (positiveHistory (h b)))) := by
      funext b
      rw [positiveHistory_past (hh b), joinHistory_past]
    simp only [max_eq_left ht.1, he]
    exact W.nonnegative _ hv a (c + t)
      ⟨add_nonneg c.property.1 ht.1, by linarith [ht.2]⟩
  bounded := by
    intro h hh a
    have hv b := joinHistory_valid (c : ℝ) c.property.1 (past b)
      (positiveHistory (h b)) (hp b) (positiveHistory_valid (hh b)).1
      (hpc b) (positiveHistory_valid (hh b)).2
    obtain ⟨U, hU, hb⟩ := W.bounded
      (fun b ↦ joinHistory c (past b) (positiveHistory (h b))) hv a
    refine ⟨U, hU, fun t ht ↦ ?_⟩
    have he : (fun b ↦ actionPast (c + t)
        (joinHistory c (past b) (positiveHistory (actionPast t (h b))))) =
        (fun b ↦ actionPast (c + t) (joinHistory c (past b) (positiveHistory (h b)))) := by
      funext b
      rw [positiveHistory_past (hh b), joinHistory_past]
    simp only [max_eq_left ht.1, he]
    exact hb (c + t) ⟨add_nonneg c.property.1 ht.1, by linarith [ht.2]⟩

variable [Fintype A] [Nonempty A]

/-- The existing residual solver's data at a cut: current physical start,
actual driver increments and exactly the closed-prefix pulse/release
durations. The elapsed world reads the joined past and future acts. The
historical declaration name is retained; action independence is not required. -/
def PhysicalGroupData.exogenousResidual (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) : ResidualGroupData A (H - c) N n T Λ where
  equations := {
    horizon_nonneg := sub_nonneg.mpr c.property.2
    member := fun a ↦ {
      data := (D.member a).data
      regular := (D.member a).regular
      rate_nonneg := (D.member a).rate_nonneg
      start := D.path a c
      driver := shiftDriver c (D.member a).driver
      driver_zero := by
        have hz : shiftTime c ⟨0, le_rfl, sub_nonneg.mpr c.property.2⟩ = c := by
          apply Subtype.ext
          exact add_zero _
        ext i
        change (D.member a).driver (shiftTime c _) i - (D.member a).driver c i = 0
        rw [hz, sub_self]
      driver_trace := by
        intro t i l
        change mindTrace ((D.member a).driver (shiftTime c t)) i l -
          mindTrace ((D.member a).driver c) i l = 0
        rw [(D.member a).driver_trace, (D.member a).driver_trace, sub_self]
      pause := (D.member a).pause
      pause_pos := (D.member a).pause_pos
      guard := (D.member a).guard
      score := (D.member a).score }
    world := D.world.elapsed c
      (fun a ↦ nativeActionHistory ((D.observe D.path (a, false)).closedPrefix c c.property.2))
      (fun a ↦ nativeActionHistory_chronological _)
      (fun a ↦ native_closed_time (D.observe D.path (a, false)) c c.property.2) }
  pulseRemaining := fun a ↦ remainingPulse c ((D.member a).pause true) 0
    (nativeActionHistory ((D.observe D.path (a, true)).closedPrefix c c.property.2))
  releaseRemaining := fun d ↦ remainingRelease c ((D.member d.1).pause d.2) 0
    (nativeActionHistory ((D.observe D.path d).closedPrefix c c.property.2))

/-- Native clocks constructed on the original physical continuation,
with elapsed time and the release duration computed from its closed prefix.
They are comparison candidates, not supplied future records. -/
def PhysicalGroupData.futureSchedule (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :=
  nativeScheduleOfPaths
    (residualGuard ((D.exogenousResidual c).releaseRemaining d)
      (fun t ↦ (D.member d.1).guard d.2 ((D.path d.1).IccExtend D.horizon_nonneg (c + t))))
    (fun t ↦ (D.member d.1).score d.2 ((D.path d.1).IccExtend D.horizon_nonneg (c + t)))
    (H - c) ((D.member d.1).pause d.2) ((D.member d.1).pause_pos d.2)
    (fun _ ↦ by unfold residualGuard; fun_prop)

/-- Finite chronological future histories are extracted from the actual
native path constructor, not chosen to make the residual equation hold. -/
def PhysicalGroupData.futureHistories (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) : FiniteClocks.Histories (A × Bool) (fun d ↦ N d.1) :=
  fun d ↦ ⟨nativeActionHistory (D.futureSchedule c d), nativeActionHistory_chronological _⟩

/-- The continuation candidate's records are its own residual native
records. The translation uses only the actual path and closed-prefix clocks,
and is valid before any world identification or physical uniqueness step. -/
theorem physical_group_future_records (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :
    (D.futureHistories c d).val = nativeActionHistory
      ((D.exogenousResidual c).observe (fun a ↦ shiftPath c (D.path a)) d) := by
  apply native_history_eq_of_observations
  · intro t ht
    change residualGuard _ _ t = residualGuard _ _ t
    unfold residualGuard
    dsimp only
    rw [shiftPath_extend D.horizon_nonneg c (D.path d.1) t ht]
    rfl
  · intro t ht
    change (D.member d.1).score d.2 ((D.path d.1).IccExtend D.horizon_nonneg (c + t)) =
      (D.member d.1).score d.2
        ((shiftPath c (D.path d.1)).IccExtend (sub_nonneg.mpr c.property.2) t)
    rw [shiftPath_extend D.horizon_nonneg c (D.path d.1) t ht]

/-- For every primitive causal world, including action-responsive input, the
original continuation satisfies the existing coupled residual problem.
All pulse and native record agreements are derived, including cut-time
events. No action-independence, physical continuation, restart or
equal-history premise is supplied. -/
theorem physical_group_exogenous_shift_solution (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) :
    ResidualGroupSolution (D.exogenousResidual c)
      (fun a ↦ shiftPath c (D.path a)) (D.futureHistories c) := by
  refine ⟨fun a ↦ ?_, physical_group_future_records D c⟩
  have hs := (physical_group_solution D a).1.shift c
  apply physicalSolution_data_before_transfer (sub_nonneg.mpr c.property.2)
    (D.member a).data _ _ _ _ ?_ ?_ (D.path a c).val
    (shiftDriver c (D.member a).driver) (shiftPath c (physicalPathValue (D.path a))) hs
  · intro t ht
    change (D.single D.history a).world.input (D.history (a, false)).val (c + t) =
      ((D.exogenousResidual c).equations.single (D.futureHistories c) a).world.input
        (D.futureHistories c (a, false)).val t
    rw [physical_group_input, physical_group_input]
    simp only [max_eq_left ht.1,
      max_eq_left (add_nonneg c.property.1 ht.1)]
    change D.world.read (c + t) _ a =
      D.world.read (c + max t 0) _ a
    rw [max_eq_left ht.1]
    congr 2
    funext b
    rw [positiveHistory_past (D.futureHistories c (b, false)).property,
      joinHistory_past]
    have hpos := native_positive_future (D.observe D.path (b, false)) c c.property.1
      c.property.2 (fun _ ↦ by fun_prop) (D.futureSchedule c (b, false))
    have hj := native_joinHistory (D.observe D.path (b, false)) c c.property.1
      c.property.2 (fun _ ↦ by fun_prop) (D.futureSchedule c (b, false))
    change actionPast (c + t) (D.history (b, false)).val =
      actionPast (c + t) (joinHistory c _
        (positiveHistory (nativeActionHistory (D.futureSchedule c (b, false)))))
    exact (congrArg (actionPast (c + t)) ((physical_group_solution D b).2 false)).trans
      ((congrArg (actionPast (c + t)) hj.symm).trans
        (congrArg (fun h ↦ actionPast (c + t) (joinHistory c
          (nativeActionHistory ((D.observe D.path (b, false)).closedPrefix c c.property.2)) h))
          hpos.symm))
  · intro t ht
    have hh : (D.history (a, true)).val = nativeActionHistory (D.observe D.path (a, true)) :=
      (physical_group_solution D a).2 true
    rw [hh]
    funext i
    exact RetainedClock.future_pulse (D.observe D.path (a, true)) c c.property.1 c.property.2
      (fun _ ↦ by fun_prop) (D.futureSchedule c (a, true)) t ht.1 i

/-- For every finite heterogeneous group with its full causal input,
the original elapsed paths and all reindexed future records equal the
existing residual solver's construction. Ordinary reflection and all signed
coordinates are retained. This is a pathwise continuation identity; replacing
the translated world by a program of current memory is a separate splice. -/
theorem physical_group_exogenous_continuation (D : PhysicalGroupData A H N n T Λ)
    (c : HorizonTime H) :
    D.futureHistories c = (D.exogenousResidual c).history ∧
      (fun a ↦ shiftPath c (D.path a)) = (D.exogenousResidual c).path :=
  residual_group_unique _ _ _ (physical_group_exogenous_shift_solution D c)

end
end MindFormal
