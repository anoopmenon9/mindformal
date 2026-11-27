import MindFormal.Example.A617Settling.ResidualNative
import MindFormal.Run.A617Settling.ClockBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Endpoints of the original residual process, retaining every sufficient coordinate. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def fullState (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (ω : Ω) : A595Continuing.GroupState A :=
  (A595Continuing.groupProgram .settling ε hε G complete H).update (s, residualSources G ω)

theorem fullState_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) :
    Measurable (fullState ε hε G complete s H) :=
  (CurrentSegmentProgram.update_measurable _).comp (measurable_const.prodMk
    ((A595Continuing.sourceLaw_empty G).continuousSources_measurable complete))

theorem fullState_physical (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (ω : Ω) (a : A) :
    ((fullState ε hε G complete s H ω).1 a).1 =
      (native ε hε G complete s a ω).path H :=
  (residual_path_eq ε hε G complete s (residualSources G ω) a H H le_rfl).symm

theorem fullState_pulse_bound (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (ω : Ω) (a : A) (i : Fin 1) :
    ((fullState ε hε G complete s H ω).1 a).2.1 i ≤
      max ((s.1 a).2.1 i)
        ((A595Continuing.groupProgram .settling ε hε G complete 0).pause (a,true)).toNNReal := by
  let D := residualSegment ε hε G complete H s (residualSources G ω)
  change RetainedClock.remainingPulse _ _ _ (D.history (a,true)).val i ≤ _
  rw [(residual_group_full_solution D).2 (a,true)]
  exact remaining_pulse_bound (D.observe D.path (a,true)) H.coe_nonneg ((s.1 a).2.1) i

theorem fullState_release_bound (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    ((fullState ε hε G complete s H ω).1 a).2.2 c ≤
      max ((s.1 a).2.2 c)
        ((A595Continuing.groupProgram .settling ε hε G complete 0).pause (a,c)).toNNReal := by
  let D := residualSegment ε hε G complete H s (residualSources G ω)
  change RetainedClock.remainingRelease _ _ _ (D.history (a,c)).val ≤ _
  rw [(residual_group_full_solution D).2 (a,c)]
  exact remaining_release_bound (D.observe D.path (a,c)) H.coe_nonneg ((s.1 a).2.2 c)

theorem fullState_distribution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) :
    G.μ.map (fullState ε hε G complete s H) =
      (A595Continuing.groupProgram .settling ε hε G complete H).kernel
        (A595Continuing.groupFreshLaw .settling ε hε G complete) s := by
  rw [A595Continuing.group_transition_law]
  exact (Measure.map_map ((CurrentSegmentProgram.update_measurable _).comp
    measurable_prodMk_left)
    ((A595Continuing.sourceLaw_empty G).continuousSources_measurable complete)).symm

end
end MindFormal.A617Settling.Residual
