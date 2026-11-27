import MindFormal.Run.A617Settling.ResidualPulseContinuation
import MindFormal.Run.ExogenousContinuation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The actual residual solution continues with its original driver increments,
closed prefix and retained work. This is a splice of the installed solver. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

def residualClosed (D : ResidualGroupData A H N n T Λ) (c : HorizonTime H)
    (d : A × Bool) :=
  nativeActionHistory ((D.observe D.path d).closedPrefix c c.property.2)

def residualElapsed (D : ResidualGroupData A H N n T Λ) (c : HorizonTime H) :
    ResidualGroupData A (H - c) N n T Λ where
  equations := {
    horizon_nonneg := sub_nonneg.mpr c.property.2
    member := fun a ↦ {
      data := (D.equations.member a).data
      regular := (D.equations.member a).regular
      rate_nonneg := (D.equations.member a).rate_nonneg
      start := D.path a c
      driver := shiftDriver c (D.equations.member a).driver
      driver_zero := by
        have hz : shiftTime c ⟨0, le_rfl, sub_nonneg.mpr c.property.2⟩ = c := by
          apply Subtype.ext
          exact add_zero _
        ext i
        change (D.equations.member a).driver (shiftTime c _) i -
          (D.equations.member a).driver c i = 0
        rw [hz, sub_self]
      driver_trace := by
        intro t i l
        change mindTrace ((D.equations.member a).driver (shiftTime c t)) i l -
          mindTrace ((D.equations.member a).driver c) i l = 0
        rw [(D.equations.member a).driver_trace, (D.equations.member a).driver_trace, sub_self]
      pause := (D.equations.member a).pause
      pause_pos := (D.equations.member a).pause_pos
      guard := (D.equations.member a).guard
      score := (D.equations.member a).score }
    world := D.equations.world.elapsed c (fun a ↦ residualClosed D c (a, false))
      (fun a ↦ nativeActionHistory_chronological _)
      (fun a ↦ native_closed_time (D.observe D.path (a, false)) c c.property.2) }
  pulseRemaining := fun a ↦ remainingPulse c ((D.equations.member a).pause true)
    (D.pulseRemaining a) (residualClosed D c (a, true))
  releaseRemaining := fun d ↦ remainingRelease c ((D.equations.member d.1).pause d.2)
    (D.releaseRemaining d) (residualClosed D c d)

def residualFutureSchedule (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :=
  nativeScheduleOfPaths
    (residualGuard ((residualElapsed D c).releaseRemaining d)
      (fun t ↦ (D.equations.member d.1).guard d.2
        ((D.path d.1).IccExtend D.equations.horizon_nonneg (c + t))))
    (fun t ↦ (D.equations.member d.1).score d.2
      ((D.path d.1).IccExtend D.equations.horizon_nonneg (c + t)))
    (H - c) ((D.equations.member d.1).pause d.2)
    ((D.equations.member d.1).pause_pos d.2)
    (fun _ ↦ by unfold residualGuard; fun_prop)

def residualFutureHistories (D : ResidualGroupData A H N n T Λ) (c : HorizonTime H) :
    FiniteClocks.Histories (A × Bool) (fun d ↦ N d.1) :=
  fun d ↦ ⟨nativeActionHistory (residualFutureSchedule D c d),
    nativeActionHistory_chronological _⟩

theorem residual_future_histories_join (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :
    joinHistory c (residualClosed D c d) (residualFutureHistories D c d).val =
      (D.history d).val := by
  rw [(residual_group_full_solution D).2 d]
  exact residual_future_join (D.releaseRemaining d) (D.observe D.path d) c
    c.property.1 c.property.2 (fun _ ↦ by fun_prop) (residualFutureSchedule D c d)

theorem residual_future_positive (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :
    positiveHistory (residualFutureHistories D c d).val =
      (residualFutureHistories D c d).val := by
  change positiveHistory (nativeActionHistory _) = nativeActionHistory _
  rw [gatedFuture_history (D.releaseRemaining d) (D.observe D.path d) c
    c.property.1 c.property.2 (fun _ ↦ by fun_prop) (residualFutureSchedule D c d)]
  exact native_positive_future (D.observe D.path d) c c.property.1 c.property.2
    (fun _ ↦ by unfold residualGuard; fun_prop) _

theorem residual_future_cutValid (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :
    CutValid c (residualClosed D c d) (residualFutureHistories D c d).val := by
  change CutValid c _ (nativeActionHistory _)
  rw [gatedFuture_history (D.releaseRemaining d) (D.observe D.path d) c
    c.property.1 c.property.2 (fun _ ↦ by fun_prop) (residualFutureSchedule D c d)]
  exact native_cutValid (D.observe D.path d) c c.property.1 c.property.2
    (fun _ ↦ by unfold residualGuard; fun_prop) _

theorem residual_future_records (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) (d : A × Bool) :
    (residualFutureHistories D c d).val = nativeActionHistory
      ((residualElapsed D c).observe (fun a ↦ shiftPath c (D.path a)) d) := by
  apply native_history_eq_of_observations
  · intro t ht
    change residualGuard _ _ t = residualGuard _ _ t
    unfold residualGuard
    dsimp only
    rw [shiftPath_extend D.equations.horizon_nonneg c (D.path d.1) t ht]
    rfl
  · intro t ht
    change (D.equations.member d.1).score d.2
      ((D.path d.1).IccExtend D.equations.horizon_nonneg (c + t)) =
      (D.equations.member d.1).score d.2
        ((shiftPath c (D.path d.1)).IccExtend (sub_nonneg.mpr c.property.2) t)
    rw [shiftPath_extend D.equations.horizon_nonneg c (D.path d.1) t ht]

theorem residual_elapsed_solution (D : ResidualGroupData A H N n T Λ)
    (c : HorizonTime H) :
    ResidualGroupSolution (residualElapsed D c)
      (fun a ↦ shiftPath c (D.path a)) (residualFutureHistories D c) := by
  refine ⟨fun a ↦ ?_, residual_future_records D c⟩
  have hs := ((residual_group_full_solution D).1 a).shift c
  apply physicalSolution_data_before_transfer (sub_nonneg.mpr c.property.2)
    (D.equations.member a).data _ _ _ _ ?_ ?_ (D.path a c).val
    (shiftDriver c (D.equations.member a).driver)
    (shiftPath c (physicalPathValue (D.path a))) hs
  · intro t ht
    rw [ResidualGroupData.input, ResidualGroupData.input]
    dsimp only
    rw [physical_group_input, physical_group_input]
    simp only [max_eq_left ht.1,
      max_eq_left (add_nonneg c.property.1 ht.1)]
    change D.equations.world.read (c + t) _ a =
      D.equations.world.read (c + max t 0) _ a
    rw [max_eq_left ht.1]
    congr 2
    funext b
    rw [positiveHistory_past (residualFutureHistories D c (b, false)).property,
      joinHistory_past, residual_future_positive D c (b, false),
      residual_future_histories_join D c (b, false)]
  · intro t ht
    change D.pulse D.history a (c + t) =
      (residualElapsed D c).pulse (residualFutureHistories D c) a t
    unfold ResidualGroupData.pulse
    rw [(residual_group_full_solution D).2 (a, true)]
    funext i
    exact residual_future_pulse (D.releaseRemaining (a, true)) (D.pulseRemaining a)
      (D.observe D.path (a, true)) c c.property.1 c.property.2
      (fun _ ↦ by fun_prop) (residualFutureSchedule D c (a, true)) t ht.1 i

end
end MindFormal.A617Settling
