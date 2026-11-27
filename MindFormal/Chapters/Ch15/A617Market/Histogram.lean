import MindTag
import MindFormal.Run.A617Market.Histogram

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld A595Trade MarketComparisonMath
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- 18.11.42, L618. P: the actual complete native finite-opportunity mark,
computed from all first acts and its random feasible ledger. H: the stated
stationary marked process has an ergodic measure-preserving shift and
positive accepted mass. C: on one probability-one event every actual
accepted-price count divided by the accepted count converges to its
normalized stationary paid mass. Bounded pointwise ergodicity is proved
via Hopf's maximal inequality; convergence itself is not a premise.
No result for a different initial component or a calendar-time sample
is inferred. Zero accepted counts use the ordinary zero quotient and
do not affect the positive-rate limit. -/
@[clause "18.11" 42]
theorem result_18_11_42_L618 {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) (T : Ω → Ω) (hT : Ergodic T μ)
    (ha : 0 < (firstPaidMass r H offers s hs).accepted Option.isSome) :
    ∀ᵐ ω ∂μ,∀ k : Fin K,Tendsto (fun n ↦
      (∑ j ∈ Finset.range n,markFlag (fun z ↦ decide (z = some k))
        (firstPaidMark offers (nativeHistories r H (T^[j] ω)) (s (T^[j] ω))))/
      (∑ j ∈ Finset.range n,markFlag Option.isSome
        (firstPaidMark offers (nativeHistories r H (T^[j] ω)) (s (T^[j] ω))))) atTop
      (𝓝 (acceptedProbability (paidMass r H offers s hs) k)) := by
  have he := histogram_ergodic (fun ω ↦ firstPaidMark offers (nativeHistories r H ω) (s ω))
    (firstPaidMark_measurable (nativeHistories_measurable r H) hs offers) T hT ha
  unfold acceptedProbability
  simp_rw [paidMass_total]
  exact he

end
end MindFormal.A617Market
