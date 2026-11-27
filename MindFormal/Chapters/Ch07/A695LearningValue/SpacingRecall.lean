import MindFormal.Example.A695LearningValue.SpacingFinite
import MindTag

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- RC1 paragraph 5: a finite native recall design has a maximizing gap
strictly inside the full allowed interval [0,3]. Both endpoint probabilities
are strictly smaller. Pairings are positive, the finite blank is common,
the probe lasts three, and every original nontrace loading is positive.
The construction starts every coordinate at zero, retains both II writers,
all III values and D4, and runs the two native clocks. Its probability read
is the actual target-awareness event. The retained activity loading is
m p²; structural/value loadings are m³; awareness m is a positive multiple
of m p² for the fixed positive p. Endpoint orders follow from the complete
training coefficient and the retained-noise passage limits; short input
changes and moving-window continuity give an attained compact maximum.
The exact finite optimizer is not identified with the leading peak 6/7.
No desired path, mean, successful event, or convergence is a premise. -/
@[clause "12.19" 11]
theorem result_12_19_11_L698 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (A595Carried.Omission.Sources 2))
    (hB : CompletedEquationGround B) :
    ∃ p : ℝ≥0, ∃ hp : (0 : ℝ) < p, ∃ n : ℕ, ∃ gstar ∈ Ioo (0 : ℝ) 3,
      IsMaxOn (spacingNativeRecall B hB p 3 (sq_pos_of_pos hp) n)
        (Icc 0 3) gstar ∧
      spacingNativeRecall B hB p 3 (sq_pos_of_pos hp) n 0 <
        spacingNativeRecall B hB p 3 (sq_pos_of_pos hp) n gstar ∧
      spacingNativeRecall B hB p 3 (sq_pos_of_pos hp) n 3 <
        spacingNativeRecall B hB p 3 (sq_pos_of_pos hp) n gstar :=
  finite_spacing_design B hB 3 (by norm_num)

end
end MindFormal.A695LearningValue.LearningLeading
