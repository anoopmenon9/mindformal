import MindFormal.Example.A641Practice.JointFinite
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory

/-- Both separate factor presentations are retained in the control.
From the same zero relation bank, actual joint teaching builds both
consequence links beyond a threshold missed by the separate history.
The full native comparison pays all 54 positive original innovations. -/
@[clause "23.9" 2]
theorem result_23_9_2_L646 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Preparation.Coord) (hB : CompletedEquationGround B)
    {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) :
    Joint.Claim B hB upper p := Joint.finite_comparison B hB hu hp

end
end MindFormal.A641Practice
