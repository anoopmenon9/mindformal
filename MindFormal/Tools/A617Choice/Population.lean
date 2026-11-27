import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory Set

/-- Split a bounded price error over certified and failed preparations.
The underlying probability may be the joint preparation/noise distribution;
no population distribution is inferred from an individual certificate. -/
theorem bounded_price_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (good : Set Ω) (hm : MeasurableSet good)
    (reported reference error : Ω → ℝ) (lo hi failure : ℝ)
    (hr : Integrable reported μ) (hv : Integrable reference μ)
    (he : IntegrableOn error good μ)
    (hbound : ∀ᵐ ω ∂μ, reported ω ∈ Icc lo hi ∧ reference ω ∈ Icc lo hi)
    (hgood : ∀ᵐ ω ∂μ.restrict good, |reported ω - reference ω| ≤ error ω)
    (hfail : μ.real goodᶜ ≤ failure) (hdiam : lo ≤ hi) :
    |(∫ ω, reported ω ∂μ) - (∫ ω, reference ω ∂μ)| ≤
      (∫ ω in good, error ω ∂μ) + (hi - lo) * failure := by
  have hd := (hr.sub hv).abs
  have hg : (∫ ω in good, |reported ω - reference ω| ∂μ) ≤
      ∫ ω in good, error ω ∂μ := integral_mono_ae hd.integrableOn he hgood
  have hb : (∫ ω in goodᶜ, |reported ω - reference ω| ∂μ) ≤
      (hi - lo) * μ.real goodᶜ := by
    calc
      _ ≤ ∫ _ in goodᶜ, hi - lo ∂μ := by
        apply integral_mono_ae hd.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_of_ae hbound] with ω hω
        change |reported ω - reference ω| ≤ hi - lo
        rw [abs_le]
        exact ⟨by linarith [hω.1.1, hω.2.2], by linarith [hω.1.2, hω.2.1]⟩
      _ = _ := by simp [mul_comm]
  have hs := integral_add_compl hm hd
  calc
    _ = |∫ ω, reported ω - reference ω ∂μ| := by rw [integral_sub hr hv]
    _ ≤ ∫ ω, |reported ω - reference ω| ∂μ := abs_integral_le_integral_abs
    _ = (∫ ω in good, |reported ω - reference ω| ∂μ) +
        ∫ ω in goodᶜ, |reported ω - reference ω| ∂μ := hs.symm
    _ ≤ (∫ ω in good, error ω ∂μ) + (hi - lo) * μ.real goodᶜ := add_le_add hg hb
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hfail (sub_nonneg.mpr hdiam))

end
end MindFormal.A617Choice
