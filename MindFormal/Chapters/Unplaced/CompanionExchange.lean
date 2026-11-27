import MindFormal.Example.CompanionExchange.Family
import MindFormal.Example.CompanionExchange.MeanSupportFamily
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PairSource → ℝ≥0 → Ω → ℝ}

/-- 18.23.1. The declared prepared pair uses its native acts to exchange
at zero. With both rewards 1/25, both prospective original-good advantages
exceed one half before the next native acts return the goods at ten.
The full moving II/III/D4, both clocks, joint strict-past world and all
56 original sources are retained. No acquisition premise is asserted.
This is a finite experiment, with no claim about life-history utility,
prevalence, permanent inefficiency or subsequent convergence. -/
@[clause "18.23" 1]
theorem result_18_23_1 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ReturnFamily hB := return_family hB hnull

/-- 18.23.2. On the specified prepared K1=K2=1/25 native pair, the
pre-return judgment and return event has probability at least
1 - 112 exp(-5*10^10), derived from the 56 original Brownian sources.
The event is constructed, rather than supplied as a success hypothesis. -/
@[clause "18.23" 2]
theorem result_18_23_2 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ReturnFamily hB := return_family hB hnull

/-- 18.23.3. On that constructed native event, both endpoint prospective
judgments strictly prefer the original assignment to the pre-return
exchange. These are the complete two feasible unit-good allocations
(complete_two_allocations); judgments are after the past trial and before
the return. The entire native experiment and its probability are included. -/
@[clause "18.23" 3]
theorem result_18_23_3 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ReturnFamily hB := return_family hB hnull

/-- 18.23.4. Every affordable unit good is tested against each person's
held endowment at the endpoint. No commodity price vector supports the
pre-return exchange: the two strict improvements force contradictory
price inequalities. The native family, endpoint event and its probability
are constructed, with the same full moving scope as 18.23.1. -/
@[clause "18.23" 4]
theorem result_18_23_4 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ReturnFamily hB := return_family hB hnull

/-- 18.23.5. The identical prepared full moving native instance with
K1=K2=4/5 keeps the exchange at its next release ten, on a constructed
original-source event with the same explicit probability lower bound.
The complete native margins and settlement are derived. -/
@[clause "18.23" 5]
theorem result_18_23_5 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    RetainFamily hB := retain_family hB hnull

/-- 18.23.6. For every separate reward pair in [1/25,4/5], W2.5's
affine reference gap and the derived full-III error give each person's
positive and negative approval intervals and next native choice. The
closed intervening band supplies its error bound without an invented
sign. Opposed strict choices leave the holding unchanged under the
joint causal world. All moving coordinates, clocks and original noise
are retained on the constructed event with the stated probability. -/
@[clause "18.23" 6]
theorem result_18_23_6 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (K : Fin 2 → ℝ) (hK : deliveryRange K) :
    IntermediateFamily hB K hK := intermediate_family hB hnull K hK

/-- 18.7.1. Every equal-rate, zero-delivery one-content III system
with a bounded differentiable independent subsystem and arbitrary finite
constant value loading has unchanged zero mean, covariance E[J] Gamma
Gamma^T and support range Gamma. The actual admitted global native
positive-diagonal witness has full support and covariance rank two at
every positive horizon. Positive reflected activity noise, positive
relation noise, nonzero full learning drift, both clocks and the original
joint sources are retained. The singular witness is constructed too. -/
@[clause "18.7" 1]
theorem result_18_7_1 {B : MeanSupport.Coord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    MeanSupport.MeanSupportFamily hB := MeanSupport.mean_support_family hB hnull

/-- 18.7.2. The same universal independent-subsystem III theorem is
paired with an admitted global native common-column witness. Its mean
is zero at every horizon, its support is the diagonal line and its
covariance rank is one, with nonzero innovation in each value coordinate.
The full moving subsystem and both native clocks remain present; no
Gaussian law, solution formula or successful run is a premise. -/
@[clause "18.7" 2]
theorem result_18_7_2 {B : MeanSupport.Coord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    MeanSupport.MeanSupportFamily hB := MeanSupport.mean_support_family hB hnull

/-- 18.7.3. Both actual admitted global native witnesses satisfy
coordinatewise C2, have identical independent activity/structure/focus
subsystems and the same positive mean variance clock, and have unchanged
zero mean. Their covariance ranks are respectively two and one at every
positive horizon. Thus C2 alone does not fix covariance rank. The general
arbitrary finite-loading calculation is included at its printed III
and independent-subsystem hypotheses. -/
@[clause "18.7" 3]
theorem result_18_7_3 {B : MeanSupport.Coord → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    MeanSupport.MeanSupportFamily hB := MeanSupport.mean_support_family hB hnull

end
end MindFormal.CompanionExchange
