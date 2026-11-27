import MindTag
import MindFormal.Tools.A640Standards.ConditionalCovariance

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- Conditional independence given a common history does not imply
unconditional product play. Its remaining covariance is precisely the
covariance of the two conditional success probabilities. The factorization
is the printed conditional-independence hold, not an assumed native law. -/
@[clause "19.63" 5]
theorem result_conditional_covariance_19_63_5_L641 {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (s t : Set Ω) (hs : MeasurableSet[mΩ] s) (ht : MeasurableSet[mΩ] t)
    (independent : μ[(s ∩ t).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
        μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    μ.real (s ∩ t) - μ.real s * μ.real t =
      ∫ ω, (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real s) *
        (μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real t) ∂μ :=
  @conditional_event_covariance Ω mΩ μ ‹IsProbabilityMeasure μ› m hm s t hs ht independent

end
end MindFormal.A640Standards
