import MindFormal.Example.ChoicePreparations.AwarenessBound

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The right-continuous deadline law includes zero with no initial act. -/
def deadlineHitProbability (H : ℝ≥0) : ℝ := if H=0 then 0 else hitProbability H

theorem zero_action_event (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    {z | ∃ t, (experiment ε hε G hG 0).supportRecord 0 false 0 z=(t,Sum.inl 0)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨t,he⟩
  let E := experiment ε hε G hG 0
  let D := E.supportHistory z
  let S := D.native 0 false
  have ha := (S.search 0).attained t 0 ((E.support_record_event_iff 0 false 0 z t 0).mp he)
  rw [S.initial_release] at ha
  have ht : t=0 := le_antisymm ha.2.1 ha.1
  subst t
  have hg := ha.2.2
  rw [native_guard,ite_eq_left rfl] at hg
  change 0 ≤ mindValue (D.state 0) 0 0 ()-mindValue (D.state 0) 0 1 ()-1 at hg
  rw [physicalGlobal_state_zero] at hg
  change 0 ≤ (0:ℝ)-0-1 at hg
  norm_num at hg

/-- Equation (12) for all finite nonnegative deadlines. The positive
branch is exactly the printed CDF; zero is handled by its actual empty
native event, avoiding a division-by-zero interpretation of that CDF. -/
theorem joint_probability_all (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    let A := {z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z=(t,Sum.inl 0)}
    max 0 (deadlineHitProbability H-4*Real.exp (-(gap H)^2/(8*ε^2*H))) ≤
      G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ∧
    G.μ.real (A \ awarenessEvent (experiment ε hε G hG H) H) ≤ deadlineHitProbability H := by
  by_cases hH : H=0
  · subst H
    dsimp only
    rw [zero_action_event]
    simp [deadlineHitProbability]
  · have hp : 0 < H := lt_of_le_of_ne (show 0 ≤ H from bot_le) (Ne.symm hH)
    simpa only [deadlineHitProbability,ite_eq_right hH] using joint_probability ε hε G hG hp

end
end MindFormal.ChoicePreparations.Awareness
