import MindFormal.Example.A617Settling.CurrentSplice
import MindFormal.Example.A617Settling.VariableCurrent
import MindFormal.Run.A617Settling.ClosedRecord
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Endpoint composition on the complete current state, including every retained clock and bit. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- The equality compares the finite solver's closed record with the installed joint read.
theorem currentCut_eq_groupAt (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    currentCut ε hε G complete L c s w = groupAt ε hε G complete L (s,w) c := by
  let D := residualSegment ε hε G complete L s w
  let P := A595Continuing.groupProgram .settling ε hε G complete L
  have hh (d : A × Bool) : residualClosed D c d = P.cutHistory (s,w) c d := by
    change nativeActionHistory ((D.observe D.path d).closedPrefix c c.property.2) =
      censorHistory ((c.val.toNNReal : ℝ≥0) : WithTop ℝ≥0) (D.history d).val
    rw [(residual_group_full_solution D).2 d]
    apply native_history_closed_censor _ _ c.val.toNNReal
    intro k
    change censorNativeEvent c _ = censorNativeEvent (c.val.toNNReal : ℝ) _
    rw [Real.coe_toNNReal _ c.property.1]
  apply Prod.ext
  · funext a
    apply Prod.ext
    · change D.path a c = D.path a c
      rfl
    · apply Prod.ext
      · change remainingPulse _ _ _ (residualClosed D c (a,true)) = _
        rw [hh]
        rfl
      · funext b
        change remainingRelease _ _ _ (residualClosed D c (a,b)) = _
        rw [hh]
        rfl
  · change A595Continuing.advanceBits s.2 (fun a ↦ residualClosed D c (a,false)) = _
    simp_rw [hh]
    rfl

set_option maxHeartbeats 800000 in
-- Coupled uniqueness and the exact native duration decoders identify the complete endpoint.
theorem current_cut_update (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (L : ℝ≥0) (c : HorizonTime (L : ℝ))
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    (A595Continuing.groupProgram .settling ε hε G complete
      ⟨L - c, sub_nonneg.mpr c.property.2⟩).update
        (currentCut ε hε G complete L c s w,
          fun j ↦ SourceReplay.shifted ⟨c,c.property.1⟩ (w j)) =
      (A595Continuing.groupProgram .settling ε hε G complete L).update (s,w) := by
  let D := residualSegment ε hε G complete L s w
  let H : ℝ≥0 := ⟨L - c, sub_nonneg.mpr c.property.2⟩
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  let q := currentCut ε hε G complete L c s w
  let v := fun j ↦ SourceReplay.shifted ⟨c,c.property.1⟩ (w j)
  have he := current_cut_continuation ε hε G complete L c s w
  change residualFutureHistories D c = (P.residual (q,v)).history ∧
    (fun a ↦ shiftPath c (D.path a)) = (P.residual (q,v)).path at he
  change P.update (q,v) = (A595Continuing.groupProgram .settling ε hε G complete L).update (s,w)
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
      · change remainingPulse (L-c) (clockPause true)
          (remainingPulse c (clockPause true) (s.1 a).2.1 (residualClosed D c (a,true)))
          (residualFutureHistories D c (a,true)).val =
          remainingPulse L (clockPause true) (s.1 a).2.1 (D.history (a,true)).val
        rw [(residual_group_full_solution D).2 (a,true)]
        exact (remainingPulse_residual_splice (D.releaseRemaining (a,true)) (D.pulseRemaining a)
          (D.observe D.path (a,true)) c c.property.1 c.property.2
          (fun _ ↦ by fun_prop) (residualFutureSchedule D c (a,true))).symm
      · funext b
        change remainingRelease (L-c) (clockPause b)
          (remainingRelease c (clockPause b) ((s.1 a).2.2 b) (residualClosed D c (a,b)))
          (residualFutureHistories D c (a,b)).val =
          remainingRelease L (clockPause b) ((s.1 a).2.2 b) (D.history (a,b)).val
        rw [(residual_group_full_solution D).2 (a,b)]
        exact (remainingRelease_residual_splice (D.releaseRemaining (a,b))
          (D.observe D.path (a,b)) c c.property.1 c.property.2
          (fun _ ↦ by fun_prop) (residualFutureSchedule D c (a,b))).symm
  · change A595Continuing.advanceBits
      (A595Continuing.advanceBits s.2 (fun a ↦ residualClosed D c (a,false)))
        (fun a ↦ (residualFutureHistories D c (a,false)).val) =
      A595Continuing.advanceBits s.2 (fun a ↦ (D.history (a,false)).val)
    rw [← A595Continuing.advanceBits_join s.2 c]
    simp_rw [residual_future_histories_join D c]

end
end MindFormal.A617Settling
