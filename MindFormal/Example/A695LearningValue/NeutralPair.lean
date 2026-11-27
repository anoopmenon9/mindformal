import MindFormal.Example.A695LearningValue.NeutralSymmetry
import MindFormal.Example.A695LearningValue.NeutralSwapTaylor
import MindFormal.Example.A695LearningValue.NeutralNonIdentification

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus Asymptotics
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def pairDelta (eps : ℝ) : ℝ := contrast eps 0 1 pairStart 2

theorem pairDelta_bounds (eps : ℝ) :
    1 / 100000000 < pairDelta eps ∧ pairDelta eps < 2001 / 100000000 :=
  ⟨(pair_gap eps).1,(pair_gap eps).2.1⟩

theorem pair_limits (eps : ℝ) :
    Tendsto (v eps 0 pairStart 0) atTop (𝓝 (5+pairDelta eps/2)) ∧
    Tendsto (v eps 0 pairStart 1) atTop (𝓝 (5-pairDelta eps/2)) ∧
    Tendsto (v eps 1 pairStart 0) atTop (𝓝 (5-pairDelta eps/2)) ∧
    Tendsto (v eps 1 pairStart 1) atTop (𝓝 (5+pairDelta eps/2)) := by
  have h0 := value_limits eps 0 1 pairStart (by norm_num [pairStart]) (by decide)
  have h1 := value_limits eps 1 0 pairStart (by norm_num [pairStart]) (by decide)
  rw [swapped_contrast eps pairStart (by norm_num [pairStart]) pairStart_pos
    (by norm_num : (0:ℝ) ≤ 2)] at h1
  exact ⟨h0.1,h0.2,h1.2,h1.1⟩

theorem pair_expansion (eps : ℝ) (winner : Fin 2) :
    (fun t ↦ contrast eps winner (1-winner) pairStart t-(1/4000000)*t^2)
      =O[𝓝[≥] (0 : ℝ)] (fun t ↦ t^3) := by
  have hh := contrast_start_expansion eps winner (1-winner) pairStart pairStart_bound
    (by fin_cases winner <;> decide)
  norm_num [pairStart] at hh
  exact hh

end
end MindFormal.A695LearningValue.Neutral
