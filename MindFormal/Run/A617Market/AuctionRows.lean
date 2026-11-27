import MindFormal.Run.A617Market.AuctionEnclosure
import MindFormal.Tools.A617Market.AuctionLearning
import MindFormal.Run.A617Market.Occupation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade MarketComparisonMath
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype K]
  {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def priceCount (k : K) (s : Book (Fin N) K × List (Option (Fill (Fin N) K))) : ℝ :=
  (s.2.countP (fun f ↦ f.map Fill.paid=some k) : ℕ)

/-- Finite period counts, or counts averaged over an invariant incoming
complete encounter. Mental states, book, clock and stream history are in
the incoming experiment. No bilateral kernel is substituted for this book. -/
def nativeCounts (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Ω → Book (Fin N) K) (k : K) : ℝ :=
  ∫ ω,priceCount k (fullSnapshot price meaning (initial ω) (nativeHistories r H ω)) ∂μ

omit [Fintype K] in
theorem nativeCounts_nonnegative (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Ω → Book (Fin N) K) (k : K) :
    0≤nativeCounts r H price meaning initial k := integral_nonneg fun _ ↦ Nat.cast_nonneg _

end
end MindFormal.A617Market.Auction
