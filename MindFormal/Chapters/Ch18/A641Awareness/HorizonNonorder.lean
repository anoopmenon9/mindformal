import MindTag
import MindFormal.Example.A641Awareness.HorizonNonorder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Longer value horizons have both possible actual awareness effects. The two complete native preparations retain every moving writer, original positive innovation and native IV/V clock. The bars and times are fixed before each nonnull measurement. -/
@[clause "23.6" 61]
theorem result_23_6_61_L645 (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (b : Bool) :
    ∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (horizonBelow P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (horizonAbove P b) G hG 2 2 (horizonRelation b) (horizonValues b) ω) q).state
          (1/((n:ℝ)+1))) 0} :=
  horizon_membership_both_directions P G hG b

end
end MindFormal.A641Awareness.ParameterFamily
