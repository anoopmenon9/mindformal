import MindTag
import MindFormal.Example.A641Awareness.RateNonorder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Raising the activity rate alone has both directions of actual later
awareness on full native matched-source runs. The two preparations, fixed
positive bars and fixed finite observation times are constructed internally;
the bar is installed in each native clock. All complete writers, original
positive innovations, floor, focus, action and strict-past returns remain. -/
@[clause "23.6" 62]
theorem result_23_6_62_L645 (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (withRate P 1 (by norm_num)) G hG (1/4) 1 100 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (withRate P 2 (by norm_num)) G hG (1/4) 1 100 0 ω) q).state
          (1/((n:ℝ)+1))) 0}) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (withRate P 2 (by norm_num)) G hG 2 1 0 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (withRate P 1 (by norm_num)) G hG 2 1 0 0 ω) q).state
          (1/((n:ℝ)+1))) 0}) :=
  rate_membership_both_directions P G hG

end
end MindFormal.A641Awareness.ParameterFamily
