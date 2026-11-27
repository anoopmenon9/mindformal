import MindFormal.Example.A617Settling.CurrentEndpoint
import MindFormal.Example.A617Settling.FullState
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Exact flow composition, retaining the immediate-event convention at the cut. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- The complete endpoint is transported across the two definitionally different horizons.
theorem current_update_add (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (c H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) :
    (A595Continuing.groupProgram .settling ε hε G complete H).update
      ((A595Continuing.groupProgram .settling ε hε G complete c).update (s,w),
        fun j ↦ SourceReplay.shifted c (w j)) =
      (A595Continuing.groupProgram .settling ε hε G complete (c+H)).update (s,w) := by
  let u : HorizonTime ((c+H : ℝ≥0) : ℝ) :=
    ⟨c, c.coe_nonneg, by change (c : ℝ) ≤ (c : ℝ) + H; linarith [H.coe_nonneg]⟩
  have he := current_cut_update ε hε G complete (c+H) u s w
  have hsize : (⟨((c+H : ℝ≥0) : ℝ) - u, sub_nonneg.mpr u.property.2⟩ : ℝ≥0) = H := by
    apply NNReal.eq
    change (c : ℝ) + H - c = H
    ring
  rw [hsize, currentCut_eq_groupAt, groupAt_prefix ε hε G complete (c+H) c
    (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ H from bot_le))] at he
  exact he

set_option maxHeartbeats 800000 in
-- Each coordinate uses its original adapted physical path or its closed native record.
theorem Residual.fullState_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) :
    Measurable[G.filtration H] (Residual.fullState ε hε G complete s H) := by
  have hh := residual_history_adapted ε hε G complete s H
  let X := Residual.fullState ε hε G complete s H
  let R := fun ω ↦ (residualSegment ε hε G complete H s (residualSources G ω)).history
  have hx (a : A) : Measurable[G.filtration H] (fun ω ↦ ((X ω).1 a).1) := by
    dsimp only [X]
    simp_rw [Residual.fullState_physical]
    exact Residual.native_path_adapted ε hε G complete s a H
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  let : MeasurableSpace Ω := G.filtration H
  change Measurable X
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro a
    apply Measurable.prodMk
    · exact hx a
    · apply Measurable.prodMk
      · exact (RetainedClock.remainingPulse_measurable H (P.pause (a,true))).comp
          ((measurable_const (a := (s.1 a).2.1)).prodMk (measurable_subtype_coe.comp
            ((measurable_pi_apply (a,true)).comp hh)))
      · apply Measurable.of_eval
        intro b
        exact (RetainedClock.remainingRelease_measurable H (P.pause (a,b))).comp
          ((measurable_const (a := (s.1 a).2.2 b)).prodMk (measurable_subtype_coe.comp
            ((measurable_pi_apply (a,b)).comp hh)))
  · change Measurable (fun ω ↦ A595Continuing.advanceBits s.2
      (fun a ↦ (R ω (a,false)).val))
    exact A595Continuing.advanceBits_measurable.comp ((measurable_const (a := s.2)).prodMk
      (Measurable.of_eval (fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply (a,false)).comp hh))))

end
end MindFormal.A617Settling
