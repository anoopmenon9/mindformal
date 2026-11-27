import MindFormal.Example.A617Settling.FullState
import MindFormal.Example.A617Settling.ResidualInformation
import MindFormal.Example.A617Settling.CodeModes
import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Joint measurability of the full current state, including the closed
native record decoders. A countable horizon cover is used only in the proof. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def finiteCurrent (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H T : ℝ≥0) (ω : Ω) : A595Continuing.GroupState A :=
  (fun a ↦
    ((native ε hε G complete s a ω).path T,
      RetainedClock.remainingPulse T 1 (s.1 a).2.1
        (censorHistory T ((residualSegment ε hε G complete H s
          (residualSources G ω)).history (a, true)).val),
      fun c ↦ RetainedClock.remainingRelease T (clockPause c) ((s.1 a).2.2 c)
        (censorHistory T ((residualSegment ε hε G complete H s
          (residualSources G ω)).history (a, c)).val)),
    A595Continuing.advanceBits s.2 (fun a ↦ censorHistory T
      ((residualSegment ε hε G complete H s (residualSources G ω)).history (a, false)).val))

theorem finiteCurrent_eq (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H T : ℝ≥0) (hT : T ≤ H) (ω : Ω) :
    finiteCurrent ε hε G complete s H T ω = fullState ε hε G complete s T ω := by
  apply Prod.ext
  · funext a
    apply Prod.ext
    · exact (fullState_physical ε hε G complete s T ω a).symm
    · apply Prod.ext
      · change RetainedClock.remainingPulse T 1 _ _ = _
        rw [← residual_history_closed_censor ε hε G complete T H hT s _ (a, true)]
        rfl
      · funext c
        change RetainedClock.remainingRelease T (clockPause c) _ _ = _
        rw [← residual_history_closed_censor ε hε G complete T H hT s _ (a, c)]
        rfl
  · change A595Continuing.advanceBits s.2 (fun a ↦ censorHistory T
      ((residualSegment ε hε G complete H s (residualSources G ω)).history (a, false)).val) = _
    simp_rw [← residual_history_closed_censor ε hε G complete T H hT s _]
    rfl

set_option maxHeartbeats 800000 in
-- The finite product carries every original physical and retained clock coordinate.
theorem finiteCurrent_joint (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × Ω ↦ finiteCurrent ε hε G complete s H p.1 p.2) := by
  have hh := (residual_history_adapted ε hε G complete s H).mono
    (G.filtration.le H) le_rfl
  have hc (c : A × Bool) : Measurable (fun p : ℝ≥0 × Ω ↦ censorHistory p.1
      ((residualSegment ε hε G complete H s (residualSources G p.2)).history c).val) :=
    measurable_censorHistory.comp (measurable_fst.withTop_coe.prodMk
      ((measurable_subtype_coe.comp ((measurable_pi_apply c).comp hh)).comp measurable_snd))
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro a
    apply Measurable.prodMk
    · have hp := (native_path_joint ε hε G complete s a).comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd)
      simpa only [Evolution.realPath, ContinuousMap.coe_mk, Function.comp_def,
        Real.toNNReal_coe] using hp
    · apply Measurable.prodMk
      · exact (RetainedClock.remainingPulse_joint_measurable 1).comp
          (((measurable_coe_nnreal_real.comp measurable_fst).prodMk
            (measurable_const (a := (s.1 a).2.1))).prodMk (hc (a, true)))
      · apply Measurable.of_eval
        intro c
        exact (RetainedClock.remainingRelease_joint_measurable (clockPause c)).comp
          (((measurable_coe_nnreal_real.comp measurable_fst).prodMk
            (measurable_const (a := (s.1 a).2.2 c))).prodMk (hc (a, c)))
  · exact A595Continuing.advanceBits_measurable.comp
      ((measurable_const (a := s.2)).prodMk (Measurable.of_eval (fun a ↦ hc (a, false))))

theorem fullState_joint (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    Measurable (fun p : ℝ≥0 × Ω ↦ fullState ε hε G complete s p.1 p.2) := by
  have hf : Measurable (fun p : ℕ × (ℝ≥0 × Ω) ↦
      finiteCurrent ε hε G complete s p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (fun H ↦ finiteCurrent_joint ε hε G complete s H)
  have hn : Measurable (fun p : ℝ≥0 × Ω ↦ ⌈(p.1 : ℝ)⌉₊) :=
    (measurable_coe_nnreal_real.comp measurable_fst).nat_ceil
  convert hf.comp (hn.prodMk measurable_id) using 1
  funext p
  symm
  apply finiteCurrent_eq ε hε G complete s _ p.1 _ p.2
  exact_mod_cast Nat.le_ceil (p.1 : ℝ)

end
end MindFormal.A617Settling.Residual
