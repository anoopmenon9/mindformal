import MindTag
import MindFormal.Example.A641Awareness.HorizonValues

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The same longer positive horizon raises an actual signed III
coordinate in one preparation and lowers it in another. Each pair has the
same entering state, positive original noise and every other primitive.
Both directions hold on positive-probability events at fixed finite times;
their signs follow from the complete moving III writers after the actual
first native act and its strict-past primary return. All II/III/D4 writers,
nonconstant gain, unequal III rates and the native IV/V clocks remain live. -/
@[clause "23.6" 70]
theorem result_23_6_70_L645 {Ω : Type*} [MeasurableSpace Ω]
    (P : ParameterFamily.Parameters) (G : EquationGround Ω ParameterFamily.Coord)
    (hG : CompletedEquationGround G) :
    (∃ n : ℕ,0<G.μ {ω |
      mindValue ((ParameterFamily.global (ParameterFamily.withHorizon P 1 (by norm_num)) G hG
        2 2 0 (ParameterFamily.preparedValues 1) ω).state (1/((n:ℝ)+1))) 0 0 ()<
      mindValue ((ParameterFamily.global (ParameterFamily.withHorizon P 2 (by norm_num)) G hG
        2 2 0 (ParameterFamily.preparedValues 1) ω).state (1/((n:ℝ)+1))) 0 0 ()}) ∧
    (∃ n : ℕ,0<G.μ {ω |
      mindValue ((ParameterFamily.global (ParameterFamily.withHorizon P 2 (by norm_num)) G hG
        2 2 0 (ParameterFamily.preparedValues (-1)) ω).state (1/((n:ℝ)+1))) 0 0 ()<
      mindValue ((ParameterFamily.global (ParameterFamily.withHorizon P 1 (by norm_num)) G hG
        2 2 0 (ParameterFamily.preparedValues (-1)) ω).state (1/((n:ℝ)+1))) 0 0 ()}) :=
  ParameterFamily.horizon_value_both_directions P G hG

end
end MindFormal.A641Awareness
