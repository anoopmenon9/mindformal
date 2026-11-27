import MindTag
import MindFormal.Tools.A617Market.Information
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Page
open scoped BigOperators

/-- 18.11.49, L618. P: arbitrary measurable complete permitted record and
response spaces, the two actual conditional record laws Z0/Z1, direct-experience
response laws D0/D1, and the recipient's common record-only randomized response
kernel K. This K includes its independent preparation, full I--V continuation,
later probes and returns; timing/no-trade data belong in Z whenever accessible.
H: all laws are probabilities and the complete record channels have TV at most
epsilon. C: at least one response-matching error is at least half the positive
part of direct-response separation minus epsilon. The proof derives data
processing for arbitrary Markov kernels from bounded measurable tests; it does
not assume response-channel closeness or restrict responses to binary actions.
For equal record channels epsilon=0 gives PM1.6. No equality to direct experience
is inferred from seeing a price. -/
@[clause "18.11" 49]
theorem result_18_11_49_L618 {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (Z₀ Z₁ : Measure S) (D₀ D₁ : Measure T)
    [IsProbabilityMeasure Z₀] [IsProbabilityMeasure Z₁]
    [IsProbabilityMeasure D₀] [IsProbabilityMeasure D₁]
    (K : Kernel S T) [IsMarkovKernel K] (ε : ℝ)
    (hε : totalVariation Z₀ Z₁ ≤ ε) :
    max (0:ℝ) (totalVariation D₀ D₁-ε)/2 ≤
      max (totalVariation D₀ (K ∘ₘ Z₀)) (totalVariation (K ∘ₘ Z₁) D₁) :=
  response_matching_lower Z₀ Z₁ D₀ D₁ K ε hε

/-- 18.11.50, L618. P: the four product outcomes of two independent fair
private bits, their exact count, and the identity of the first bit. C: the
conditional mean given count is count/2 and its expected conditional variance
is exactly 1/8. Moreover every estimator from an anonymous count-only complete
record, on an arbitrary measurable record space, has squared-error risk at
least 1/8. The three record laws may contain all timing, probes, no-trade and
returns, but depend on the count alone. H for the real risk formula: the four
nonnegative squared-error terms are integrable. No private bit is given to
this recipient; a trader retaining its own bit has a different instrument. -/
@[clause "18.11" 50]
theorem result_18_11_50_L618 :
    ((∀ z : Fin 3, fiberMean (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount firstBit z=
      (z.val:ℝ)/2) ∧
      (∑ z : Fin 3, fiberMass (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount z*
        fiberVariance (fun _ : Bool × Bool ↦ (1/4:ℝ)) privateCount firstBit z)=1/8) ∧
    ∀ {T : Type*} [MeasurableSpace T] (R₀ R₁ R₂ : Measure T)
      [IsProbabilityMeasure R₀] [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
      (g : T → ℝ), Integrable (fun z ↦ (g z)^2) R₀ →
      Integrable (fun z ↦ (g z)^2) R₁ → Integrable (fun z ↦ (1-g z)^2) R₁ →
      Integrable (fun z ↦ (1-g z)^2) R₂ →
      (1/8:ℝ) ≤ ((∫ z,(g z)^2 ∂ R₀)+(∫ z,(g z)^2 ∂ R₁)+
        (∫ z,(1-g z)^2 ∂ R₁)+(∫ z,(1-g z)^2 ∂ R₂))/4 :=
  ⟨two_bits_count_variance,@anonymous_bits_risk⟩

end
end MindFormal.A617Market
