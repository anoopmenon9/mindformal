import MindFormal.Example.ReceptionExtension.Separation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The common coordinates in RV1.8 are exactly the full own states
of the actual pair, with the displayed unit change on the second member. -/
theorem newMember_state (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h →
      (((newMember m ε h hε hh G hG).supportHistory ω).path t).val=
      if m then UnitTransport.state 2
        (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val
      else (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val := by
  filter_upwards [UnitTransport.own_state
    (newExperiment 20 ε h (by norm_num) hε hh G hG) 2 (by norm_num)] with ω hω m t ht
  cases m
  · rfl
  · exact hω t ht

/-- Both native scores of the actual scaled member equal the full
unscaled score used for the strict margin calculation. -/
theorem newMember_scores (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h → ∀ c i,
      (newMember m ε h hε hh G hG).mind.reads.scores c
        (((newMember m ε h hε hh G hG).supportHistory ω).path t) i=
      score (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val i := by
  filter_upwards [newMember_state ε h hε hh G hG] with ω hω m t ht c i
  cases m with
  | false => exact scores 0 ε h _ c i
  | true =>
    let D := (newExperiment 20 ε h (by norm_num) hε hh G hG).supportHistory ω
    let F := (newMember true ε h hε hh G hG).supportHistory ω
    have hp : F.path t=physicalRetract (UnitTransport.state 2 (D.path t).val) := by
      have he := hω true t ht
      change (F.path t).val=UnitTransport.state 2 (D.path t).val at he
      rw [←he]
      exact (Subtype.ext (physicalRetract_of_physical (F.path t).property)).symm
    have hr : physicalRetract (D.path t).val=D.path t :=
      Subtype.ext (physicalRetract_of_physical (D.path t).property)
    change (UnitTransport.rescale (mind 20 ε h) 2 (by norm_num)).reads.scores c
      (F.path t) i=score (D.path t).val i
    rw [hp,UnitTransport.scores,hr]
    exact scores 20 ε h _ c i

end
end MindFormal.ReceptionExtension
