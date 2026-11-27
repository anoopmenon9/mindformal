import MindFormal.Example.A695LearningValue.NeutralNoiseLaws

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_pair_inputs (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, (actual eps heps 0 pairStart G hG ω).input =
      (actual eps heps 1 pairStart G hG ω).input := by
  filter_upwards [physicalBrownian_good_ae (noiseData eps heps 0 pairStart G hG),
    physicalBrownian_good_ae (noiseData eps heps 1 pairStart G hG)] with ω h0 h1
  funext t
  rw [actual_input eps heps 0 pairStart G hG ω h0 t,
    actual_input eps heps 1 pairStart G hG ω h1 t]

theorem actual_initial_bank (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 2) :
    mindValue ((actual eps heps winner pairStart G hG ω).state 0) i 0 () = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.A695LearningValue.Neutral
