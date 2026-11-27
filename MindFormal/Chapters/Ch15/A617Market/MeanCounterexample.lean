import MindTag
import MindFormal.Example.A617Market.MeanCounterexample

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory GroupsWorld ReceiptTiming
open scoped NNReal

/-- 18.11.2, L618. P: two legal native F4 market continuations with the
same admitted moving minds, original sources and complete entering states.
H: the existing completed/right-continuous Brownian ground; positive noise.
C: the whole entering state banks agree almost surely, hence every entering
value mean agrees, while actual first acts and funded settlement generate
respectively the certain price-zero and certain price-one marks. Both
accept with probability one. This constructs two different accepted laws;
the different permitted physical offer calendars are explicit world data,
as in MN1 P1. Desired successes are not fields of the two runs. -/
@[clause "18.11" 2]
theorem result_18_11_2_L618 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    [ℱ.IsRightContinuous] {B : Source → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) {ε : ℝ} (hε : 0<ε)
    (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U) :
    ∃ (low : MeanCounterexample.Run hB hε false) (high : MeanCounterexample.Run hB hε true),
      (∀ᵐ ω ∂μ,∀ p,low.native.path p 0 ω=high.native.path p 0 ω) ∧
      (∀ p i k v,(∫ ω,mindValue (low.native.path p 0 ω) i k v ∂μ)=
        ∫ ω,mindValue (high.native.path p 0 ω) i k v ∂μ) ∧
      (∀ᵐ ω ∂μ,MeanCounterexample.Run.mark hB hε low ω=some 0 ∧
        MeanCounterexample.Run.mark hB hε high ω=some 1) := by
  obtain ⟨low,high,h0,hm⟩ := MeanCounterexample.exists_pair hB hε hnull
  refine ⟨low,high,h0,?_,hm⟩
  intro p i k v
  apply integral_congr_ae
  filter_upwards [h0] with ω hω
  rw [hω p]

end
end MindFormal.A617Market
