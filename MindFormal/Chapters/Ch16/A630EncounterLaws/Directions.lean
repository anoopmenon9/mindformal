import MindTag
import MindFormal.Example.A630EncounterLaws.OppositeActs

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- There is no unconditional direction toward a named act for any of
the three interventions. For each knob the constructed admitted family
has both a strict increase and a strict decrease in the actual native
act probability. Knob zero doubles the nonconstant surprise gain, knob
one doubles the reward rate in the increasing case and the cost rate in
the decreasing case, and knob two increases the attended-drive slope.
Within a pair the initial state, world, bar, other primitives and positive
original row amplitude agree. Every original W/x/value source, both II
writers, both signed value kinds, the full pool and D4 remain. The native
first focus and every V mark are derived from the full solver; successful
histories and probability enclosures are conclusions. The lower case has
act probability at most 1/100 and the upper case at least 99/100. This is
an existential counterexample to an unrestricted sign, with a constant
world as its legitimate witness; it asserts no invariant native law. The
only external data are a completed finite original-source Brownian ground. -/
@[clause "19.13" 13]
theorem result_19_13_13_L631 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Opposite.Coord) (hB : CompletedEquationGround B) :
    (∀ k up high (ε bar : ℝ),0<ε → InstanceAdmission (Opposite.mind k up high ε bar)) ∧
    ∀ (k : Fin 3) (up : Bool),∃ h : ℝ≥0,∃ bar ε : ℝ,∃ hε : 0<ε,
      0<h ∧ h<Opposite.horizon ∧
      B.μ.real (Opposite.actEvent B hB k up (!up) ε bar hε h)≤1/100 ∧
      99/100≤B.μ.real (Opposite.actEvent B hB k up up ε bar hε h) ∧
      (if up then
        B.μ.real (Opposite.actEvent B hB k up false ε bar hε h)<
          B.μ.real (Opposite.actEvent B hB k up true ε bar hε h)
      else
        B.μ.real (Opposite.actEvent B hB k up true ε bar hε h)<
          B.μ.real (Opposite.actEvent B hB k up false ε bar hε h)) := by
  refine ⟨fun k up high ε bar hε ↦ Opposite.admitted k up high hε bar,?_⟩
  intro k up
  obtain ⟨h,bar,ε,hε,hh,hhH,hlow,hhigh⟩ := Opposite.opposite_act_probabilities B hB k up
  refine ⟨h,bar,ε,hε,hh,hhH,hlow,hhigh,?_⟩
  cases up
  · change B.μ.real (Opposite.actEvent B hB k false true ε bar hε h)<
      B.μ.real (Opposite.actEvent B hB k false false ε bar hε h)
    simp only [Bool.not_false] at hlow
    linarith
  · change B.μ.real (Opposite.actEvent B hB k true false ε bar hε h)<
      B.μ.real (Opposite.actEvent B hB k true true ε bar hε h)
    simp only [Bool.not_true] at hlow
    linarith

end
end MindFormal.A630EncounterLaws
