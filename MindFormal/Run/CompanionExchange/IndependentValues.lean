import MindFormal.Run.CompanionExchange.LoadedFormula
import MindFormal.Tools.CompanionExchange.LoadedBank

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Every independent-subsystem, equal-rate, zero-delivery one-content
III solution has constant zero mean, the asserted covariance and exactly
the loading range as support. The only dynamic premise is III itself;
neither an integrating-factor solution nor a Gaussian law is assumed. -/
theorem independent_values_statistics (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {H : ℝ≥0} (hH : 0 < H)
    (X : Ω → C1Presence H) (hX : Measurable X)
    (hi : IndepFun X (sourceBank hB) μ) (Γ : I → J → ℝ)
    (v : Ω → C(ℝ, I → ℝ))
    (he : ∀ᵐ ω ∂μ, ∀ i, ∀ s ∈ Icc 0 (H : ℝ), v ω s i =
      (∫ u in (0 : ℝ)..s,
        (η * (X ω).val.1 u * ((X ω).val.2 u - (X ω).val.1 u / τ)) * v ω u i) +
          ∑ j, Γ i j * (B j s.toNNReal ω - B j 0 ω)) :
    ValueStatistics μ Γ (meanClock η τ H X μ) (fun ω i ↦ v ω H i) := by
  apply (loadedBank_statistics hB hη hτ hH X hX hi Γ).congr
  filter_upwards [loaded_value_formula hB η τ H X Γ v he] with ω hh
  exact hh.symm

/-- Universal scope of 18.7's linear III calculation. Its arbitrary
finite coordinates, loading and original source bank are quantified,
independently of the concrete two-value witnesses below. -/
def IndependentValuePrinciple (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) : Prop :=
  ∀ (I J : Type) [Finite I] [Fintype J] (B : J → ℝ≥0 → Ω → ℝ)
    (hB : BrownianFiltration μ ℱ B) (η τ : ℝ) (_hη : 0 < η) (_hτ : 0 < τ)
    (H : ℝ≥0) (_hH : 0 < H) (X : Ω → C1Presence H) (_hX : Measurable X)
    (_hi : IndepFun X (sourceBank hB) μ) (Γ : I → J → ℝ) (v : Ω → C(ℝ, I → ℝ)),
    (∀ᵐ ω ∂μ, ∀ i, ∀ s ∈ Icc 0 (H : ℝ), v ω s i =
      (∫ u in (0 : ℝ)..s,
        (η * (X ω).val.1 u * ((X ω).val.2 u - (X ω).val.1 u / τ)) * v ω u i) +
          ∑ j, Γ i j * (B j s.toNNReal ω - B j 0 ω)) →
      ValueStatistics μ Γ (meanClock η τ H X μ) (fun ω i ↦ v ω H i)

theorem independent_value_principle : IndependentValuePrinciple μ ℱ := by
  intro I J _ _ B hB η τ hη hτ H hH X hX hi Γ v he
  exact independent_values_statistics hB hη hτ hH X hX hi Γ v he

end
end MindFormal.CompanionExchange
