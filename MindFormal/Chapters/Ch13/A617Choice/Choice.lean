import MindFormal.Chapters.Ch13.A617Choice.Prospect
import MindFormal.Chapters.Ch13.A617Choice.Framing
import MindFormal.Chapters.Ch13.A617Choice.CashInverse
import MindFormal.Chapters.Ch13.A617Choice.CashInstrument
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 16.25.1. This conjunction retains the entire public
propositions, including their independently calibrated representation,
full residual and local read conditions. Complete-pool gain/loss curves,
all four curvature-ratio tests, their stake regimes, separable and
cumulative Allais alternatives and the framing inequalities are proved.
The original complete experiment supplies the F1 event and both calibrated
routes to its actual native race, rather than a global-forecast optimizer.

The final universally quantified components are the complete native
saved/lost preparation/population theorem, monotone-comparator inverse
and rational fourfold signs, and the carried-history finite-grid cash
instrument. They retain both clocks, all query and instrument failures,
positive derivative margins or inverse/interval/censor alternatives and
the entire-interval direction test. Thus the repeated cash comparison is
part of this conclusion. Its requirements are not inferred from an
isolated direct choice, and no percentages or prices are fitted. -/
@[clause "16.25" 1]
theorem result_16_25_1_L621 (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) :
    ChoiceCurvature.CurveClaims ∧ ChoiceCurvature.ComparisonClaims ∧
    ChoiceCurvature.StakeClaims ∧ ChoiceCurvature.SeparableClaims ∧
    ChoiceCurvature.CumulativeClaims ∧ FramingAlgebra ∧
    DescriptionConclusion T D ∧ LocalValueRoute T ∧ RelationOrdering ∧ RelationRoute T ∧
    Proven (@result_16_25_7_L621) ∧ CashInverseClaims ∧
    Proven (@result_16_25_11_L621) :=
  And.intro ChoiceCurvature.curve_claims
    (And.intro ChoiceCurvature.comparison_claims
    (And.intro ChoiceCurvature.stake_claims
    (And.intro ChoiceCurvature.separable_claims
    (And.intro ChoiceCurvature.cumulative_claims
    (And.intro framing_algebra
    (And.intro (description_conclusion T D)
    (And.intro (local_value_route T)
    (And.intro relation_ordering
    (And.intro (relation_route T)
    (And.intro (@result_16_25_7_L621)
    (And.intro result_16_25_10_L621 (@result_16_25_11_L621))))))))))))

end
end MindFormal.A617Choice
