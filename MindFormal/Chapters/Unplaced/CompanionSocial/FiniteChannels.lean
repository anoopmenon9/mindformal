import MindTag
import MindFormal.Tools.CompanionSocial.FiniteChannels

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open scoped ENNReal

/-- 19.12.1: the supplied countable finite-label/robust-time-cell private
records are conditionally independent given the ACTUAL exogenous source,
with each conditional label mass positive almost surely. Their actual
joint support is full; every exact common real variable, including null
modifications, is constant, and every event common to the COMPLETED private
fields has probability zero or one. Conditional masses may vary with Z:
no uninformative-source premise, noise-rank inference, or continuous-path
instrument is used. -/
@[clause "19.12" 1]
theorem result_19_12_1 {Ω R S Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace S] [MeasurableSpace Z]
    [Countable R] [Countable S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (source : Ω → Z) (X : Ω → R) (Y : Ω → S)
    (C : ConditionalPrivateChannel μ source X Y)
    (leftPositive : ∀ r, ∀ᵐ z ∂μ.map source, C.leftProbability z r ≠ 0)
    (rightPositive : ∀ s, ∀ᵐ z ∂μ.map source, C.rightProbability z s ≠ 0) :
    (∀ r s, supportPair μ X Y r s) ∧
    (∀ (f : R → ℝ) (g : S → ℝ) (U : Ω → ℝ),
      ((fun ω ↦ f (X ω)) =ᵐ[μ] U) → ((fun ω ↦ g (Y ω)) =ᵐ[μ] U) →
      ∃ v, U =ᵐ[μ] fun _ ↦ v) ∧
    ∀ (E : Set Ω) (A : Set R) (B : Set S),
      MeasurableSet A → MeasurableSet B →
      (∀ᵐ ω ∂μ, X ω ∈ A ↔ ω ∈ E) → (∀ᵐ ω ∂μ, Y ω ∈ B ↔ ω ∈ E) →
      μ E = 0 ∨ μ E = 1 := by
  have hp := conditional_full_support μ source X Y C leftPositive rightPositive
  refine ⟨hp, ?_, ?_⟩
  · intro f g U hl hr
    obtain ⟨v, _, _, hv⟩ := full_support_common_constant μ X Y hp f g U hl hr
    exact ⟨v, hv⟩
  · intro E A B _ _ hl hr
    exact full_support_common_event μ X Y hp E A B hl hr

end
end MindFormal.CompanionSocial
