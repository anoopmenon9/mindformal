import MindFormal.Tools.A695LearningValue.MarkClock
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open scoped unitInterval ENNReal BigOperators

/-- P: 10.17.13 / CC9.8, the m-th received conjunction mark. H: a
constant conditional mark probability tested against the entire past,
including all actions; m ≥ 1. C: independent marks, the exact mass and CDF,
mean m/p when p > 0, infinity almost surely at zero and exactly m at one.
Other received marks, clocks, III, focus and action branches are unrestricted.
This is a recurrence index, not a formation count or formation average. The
finite pattern law and all waiting laws are derived, not hypotheses. -/
@[clause "10.17" 13]
theorem result_10_17_13_L698 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mark : ℕ → Set Ω) (p : I)
    (h : ConditionalMarks (μ := μ) ℱ mark p) (m : ℕ) (hm : 1 ≤ m) :
    iIndepSet mark μ ∧
    (∀ K : ℕ, m ≤ K → μ.real {ω |
      BernoulliSlots.waitingSlots (X := ConditionalMarks.stream (mark := mark)) m ω = (K : ℝ≥0∞)} =
        ((K - 1).choose (m - 1) : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (K - m)) ∧
    (∀ K : ℕ, μ.real {ω |
      BernoulliSlots.waitingSlots (X := ConditionalMarks.stream (mark := mark)) m ω ≤ (K : ℝ≥0∞)} =
        ∑ d ∈ Finset.Icc m K, (K.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (K - d)) ∧
    (0 < (p : ℝ) →
      (∫⁻ ω, BernoulliSlots.waitingSlots (X := ConditionalMarks.stream (mark := mark)) m ω ∂μ) =
        ENNReal.ofReal ((m : ℝ) / (p : ℝ))) ∧
    ((p : ℝ) = 0 → ∀ᵐ ω ∂μ,
      BernoulliSlots.waitingSlots (X := ConditionalMarks.stream (mark := mark)) m ω = ∞) ∧
    ((p : ℝ) = 1 → ∀ᵐ ω ∂μ,
      BernoulliSlots.waitingSlots (X := ConditionalMarks.stream (mark := mark)) m ω = (m : ℝ≥0∞)) :=
  ⟨h.independent, h.wait_mass hm, h.wait_cdf m,
    fun hp ↦ h.slots.expected_waitingSlots hp m, h.wait_zero hm, h.wait_one m⟩

end
end MindFormal.A695LearningValue
