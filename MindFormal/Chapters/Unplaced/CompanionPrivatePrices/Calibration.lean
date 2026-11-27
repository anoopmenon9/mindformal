import MindTag
import MindFormal.Run.CompanionPrivatePrices.AcceptedPriceChannel
import MindFormal.Tools.CompanionPrivatePrices.Calibration
import MindFormal.Example.CompanionPrivatePrices.ChannelControls

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld MarketComparisonMath
open scoped NNReal BigOperators

/-- 18.17.2, L873. For the declared squared-price scoring proxy, the pooled
benchmark wins against EACH declared rival exactly at the displayed actual
conditional-mean calibrations. The means use native paid prices and positive
acceptance, retaining the complete market, all writers, both clocks and noise.
This is an expected fit criterion; it does not assert a significance level,
ascribe the B/C replication failure to a cause, or replace another field
scoring rule by squared loss. Different declared scoring rules must be
evaluated on the same actual price law. -/
@[clause "18.17" 2]
theorem result_18_17_2
    {Ω Θ J Rival : Type*} [mΩ : MeasurableSpace Ω] [Fintype Θ]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (C : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (weight pooled : Θ → ℝ) (rivals : Rival → Θ → ℝ) :
    (∀ rival, 0 < fitGap weight C.law C.price pooled (rivals rival)) ↔
      (∀ rival, 0 < 2 * ∑ θ, weight θ * (pooled θ - rivals rival θ) *
        (priceMean (C.law θ) C.price - (pooled θ + rivals rival θ) / 2)) := by
  simp only [fitGap_calibration weight C.law C.price pooled _
    (fun θ ↦ (C.probability θ).2)]

/-- 18.17.4, L873. The named held affine reference has perfectly
state-separating PRICE LAWS for every positive contrast, yet below one half
loses both the prior and maximin fit comparisons. The quarter/unit values
and equal-channel zero contrast are proved, not supplied. These are held
quote-calibration comparisons; no interface feeds a pooled answer to traders
and no native acquisition/calibration or experimental significance is asserted.
The full moving finite transfer requires 18.17.7's separate allowances. -/
@[clause "18.17" 4]
theorem result_18_17_4 :
    (∀ contrast : ℝ, 0 < contrast → contrast < 1 / 2 →
      Function.Injective (affinePriceLaw contrast) ∧
        affineGap contrast 3 < 0 ∧ affineGap contrast 1 < 0) ∧
    (∃ contrast : ℝ, 0 < contrast ∧ contrast ≤ 1 ∧
      Function.Injective (affinePriceLaw contrast) ∧
        affineGap contrast 3 < 0 ∧ affineGap contrast 1 < 0) ∧
    ((affineQuote (1 / 4) 0 = 1 ∧ affineQuote (1 / 4) 1 = 3 / 2 ∧
      affineQuote (1 / 4) 2 = 2) ∧
      (affineGap (1 / 4) 3 = -4 / 3 ∧ affineGap (1 / 4) 1 = -10 / 3) ∧
      (affineGap 1 3 = 8 / 3 ∧ affineGap 1 1 = 20 / 3)) ∧
    (∀ s t, affinePriceLaw 0 s = affinePriceLaw 0 t) :=
  ⟨fun _ positive small ↦ affine_separates_but_loses positive small,
    reference_counterexample, affine_quarter_and_unit, affine_equal_channel⟩

end
end MindFormal.CompanionPrivatePrices
