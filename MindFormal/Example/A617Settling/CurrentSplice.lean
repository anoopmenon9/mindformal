import MindFormal.Example.A617Settling.CodeModes
import MindFormal.Run.A617Settling.ResidualElapsed
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! ST7's actual residual process splices from every full preparation.
The closed cut updates bits, pulse and both releases before continuation. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def currentCut (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    A595Continuing.GroupState A :=
  let D := residualSegment ε hε G complete L s w
  (fun a ↦ (D.path a c,
    remainingPulse c (clockPause true) (s.1 a).2.1 (residualClosed D c (a, true)),
    fun b ↦ remainingRelease c (clockPause b) ((s.1 a).2.2 b) (residualClosed D c (a, b))),
    A595Continuing.advanceBits s.2 (fun a ↦ residualClosed D c (a, false)))

omit [Nonempty A] in
theorem current_cut_driver (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A) :
    shiftDriver c ((residualSegment ε hε G complete L s w).equations.member a).driver =
      (A595Continuing.groupProgram .settling ε hε G complete
        ⟨L - c, sub_nonneg.mpr c.property.2⟩).driver
        (fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (w j)) a := by
  exact (A595Continuing.groupWorld .settling ε G (fun _ ↦ false)).cut_driver
    (A595Continuing.group_admission .settling ε hε)
    (A595Continuing.groupConstantNoise .settling ε) complete
    (A595Continuing.groupPreparation G (fun _ ↦ UnconfinedLearning.zeroStart))
    ((fun a ↦ (s.1 a).1), s.2, w) L c a

set_option maxHeartbeats 800000 in
-- All simultaneous clock and bit updates are compared on the same constructed continuation.
theorem current_cut_solution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    let D := residualSegment ε hε G complete L s w
    let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
    let R := residualSegment ε hε G complete H (currentCut ε hε G complete L c s w)
      (fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (w j))
    ResidualGroupSolution R (fun a ↦ shiftPath c (D.path a)) (residualFutureHistories D c) := by
  dsimp only
  let D := residualSegment ε hε G complete L s w
  let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
  let q := currentCut ε hε G complete L c s w
  let v := fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (w j)
  let R := residualSegment ε hε G complete H q v
  change ResidualGroupSolution R _ _
  refine ⟨fun a ↦ ?_, fun d ↦ ?_⟩
  · have hx := ((residual_group_full_solution D).1 a).shift c
    have hd := current_cut_driver ε hε G complete L c s w a
    change shiftDriver c (D.equations.member a).driver = (R.equations.member a).driver at hd
    change PhysicalFixedSolution _ (R.equations.member a).data _ _
      (R.equations.member a).start.val (shiftDriver c (D.equations.member a).driver)
        (physicalPathValue (shiftPath c (D.path a))) at hx
    rw [hd] at hx
    apply physicalSolution_data_open_transfer H.coe_nonneg (R.equations.member a).data
      _ _ (R.input (residualFutureHistories D c) a) (R.pulse (residualFutureHistories D c) a)
      ?_ ?_ _ _ _ hx
    · intro t ht
      change D.input D.history a (c + t) = R.input (residualFutureHistories D c) a t
      rw [segment_input_read ε hε G complete L s w D.history a
        (add_nonneg c.property.1 ht.1.le),
        segment_input_read ε hε G complete H q v (residualFutureHistories D c) a ht.1.le]
      have he : (fun b ↦ actionPast (c + t) (D.history (b, false)).val) =
          (fun b ↦ joinHistory c (residualClosed D c (b, false))
            (actionPast t (residualFutureHistories D c (b, false)).val)) := by
        funext b
        rw [← residual_future_histories_join D c (b, false)]
        exact actionPast_join_positive c t ht.1 _ _
          (native_closed_time (D.observe D.path (b, false)) c c.property.2)
      rw [he, A595Continuing.advanceBits_join]
      rfl
    · intro t ht
      change D.pulse D.history a (c + t) = R.pulse (residualFutureHistories D c) a t
      unfold ResidualGroupData.pulse
      rw [(residual_group_full_solution D).2 (a, true)]
      funext i
      exact residual_future_pulse (D.releaseRemaining (a, true)) (D.pulseRemaining a)
        (D.observe D.path (a, true)) c c.property.1 c.property.2
        (fun _ ↦ by fun_prop) (residualFutureSchedule D c (a, true)) t ht.1.le i
  · exact residual_future_records D c d

theorem current_cut_continuation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    let D := residualSegment ε hε G complete L s w
    let R := residualSegment ε hε G complete ⟨L - c, sub_nonneg.mpr c.property.2⟩
      (currentCut ε hε G complete L c s w)
      (fun j ↦ SourceReplay.shifted ⟨c, c.property.1⟩ (w j))
    residualFutureHistories D c = R.history ∧
      (fun a ↦ shiftPath c (D.path a)) = R.path :=
  residual_group_unique _ _ _ (current_cut_solution ε hε G complete L c s w)

end
end MindFormal.A617Settling
