import MindFormal.Tools.A617Choice.Population
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory Set

/-- 16.25.12; DW5.10's population qualification. Under the specified joint
preparation/continuation distribution, integrate the successful native
instrument error and charge the entire failed tail. Both prices must lie
in the stated common interval (or have the corresponding separately proved
tail control); individual high-probability signs alone imply no mean.
The successful error can be e/slope+grid from 16.25.11 or the appropriate
inverse-interval error. The inequality retains its actual average rather
than fitting a mean from individual bounds. No independence, acquisition
or innovation centering is inferred. -/
@[clause "16.25" 12]
theorem result_16_25_12_L621 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (good : Set Ω) (hm : MeasurableSet good)
    (reported reference error : Ω → ℝ) (lo hi failure : ℝ)
    (hr : Integrable reported μ) (hv : Integrable reference μ)
    (he : IntegrableOn error good μ)
    (hbound : ∀ᵐ ω ∂μ, reported ω ∈ Icc lo hi ∧ reference ω ∈ Icc lo hi)
    (hgood : ∀ᵐ ω ∂μ.restrict good, |reported ω - reference ω| ≤ error ω)
    (hfail : μ.real goodᶜ ≤ failure) (hdiam : lo ≤ hi) :
    |(∫ ω, reported ω ∂μ) - (∫ ω, reference ω ∂μ)| ≤
      (∫ ω in good, error ω ∂μ) + (hi - lo) * failure :=
  bounded_price_mean good hm reported reference error lo hi failure
    hr hv he hbound hgood hfail hdiam

end
end MindFormal.A617Choice
