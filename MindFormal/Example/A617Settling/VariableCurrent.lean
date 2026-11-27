import MindFormal.Example.A617Settling.CurrentJoint
import MindFormal.Run.CurrentOccupation
import MindFormal.Tools.A617Settling.CountableObservation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Joint current-state update in the preparation, original source and
observation time, using the installed measurable in-segment reads. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def groupAt (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (p : A595Continuing.GroupState A × A595Continuing.GroupSource A)
    (t : HorizonTime (H : ℝ)) : A595Continuing.GroupState A :=
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  (P.mindsAt p t, A595Continuing.advanceBits p.1.2 (fun a ↦ P.cutHistory p t (a, false)))

set_option maxHeartbeats 800000 in
-- The installed joint mind and clock read is specialized to the complete ST7 bit memory.
theorem groupAt_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) :
    Measurable (fun p : (A595Continuing.GroupState A × A595Continuing.GroupSource A) ×
      HorizonTime (H : ℝ) ↦ groupAt ε hε G complete H p.1 p.2) := by
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  exact P.mindsAt_measurable.prodMk (A595Continuing.advanceBits_measurable.comp
    (measurable_fst.fst.snd.prodMk
      (Measurable.of_eval (fun a ↦ P.cutHistory_measurable (a, false)))))

set_option maxHeartbeats 800000 in
-- Closed prefix consistency transports every clock, pulse and bit of the installed update.
theorem groupAt_prefix (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H T : ℝ≥0) (hT : T ≤ H)
    (p : A595Continuing.GroupState A × A595Continuing.GroupSource A) :
    groupAt ε hε G complete H p ⟨T, T.coe_nonneg, hT⟩ =
      (A595Continuing.groupProgram .settling ε hε G complete T).update p := by
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  have hh (c : A × Bool) : P.cutHistory p ⟨T, T.coe_nonneg, hT⟩ c =
      ((residualSegment ε hε G complete T p.1 p.2).history c).val := by
    change censorHistory ((T : ℝ).toNNReal : WithTop NNReal) _ = _
    rw [Real.toNNReal_coe]
    exact (residual_history_closed_censor ε hε G complete T H hT p.1 p.2 c).symm
  apply Prod.ext
  · funext a
    apply Prod.ext
    · change (residualSegment ε hε G complete H p.1 p.2).path a ⟨T, T.coe_nonneg, hT⟩ = _
      exact congrArg (fun f : C(HorizonTime (T : ℝ), PhysicalState 1 2 Unit Unit) ↦
        f ⟨T, T.coe_nonneg, le_rfl⟩)
        (residual_path_compatible ε hε G complete T H hT p.1 p.2 a)
    · apply Prod.ext
      · change RetainedClock.remainingPulse T 1 _ (P.cutHistory _ _ _) = _
        rw [hh]
        rfl
      · funext c
        change RetainedClock.remainingRelease T (clockPause c) _ (P.cutHistory _ _ _) = _
        rw [hh]
        rfl
  · change A595Continuing.advanceBits p.1.2 (fun a ↦ P.cutHistory p _ (a, false)) = _
    simp_rw [hh]
    rfl

set_option maxHeartbeats 800000 in
-- A countable cover glues the installed finite-horizon reads without unfolding their solver.
set_option backward.isDefEq.respectTransparency true in
theorem variable_update_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Measurable (fun p : (A595Continuing.GroupState A × A595Continuing.GroupSource A) × ℝ≥0 ↦
      (A595Continuing.groupProgram .settling ε hε G complete p.2).update p.1) := by
  refine measurable_horizon_glue
    (X := A595Continuing.GroupState A × A595Continuing.GroupSource A)
    (Y := A595Continuing.GroupState A)
    (fun T p ↦ (A595Continuing.groupProgram .settling ε hε G complete T).update p)
    (fun H p ↦ groupAt ε hε G complete (H : ℝ≥0) p.1 p.2) ?_ ?_
  · intro H
    exact groupAt_measurable ε hε G complete H
  · intro H T hT p
    exact groupAt_prefix ε hε G complete H T hT p

end
end MindFormal.A617Settling
