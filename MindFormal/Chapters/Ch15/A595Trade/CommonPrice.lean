import MindTag
import MindFormal.Run.A595Trade.FinitePrice
import MindFormal.Tools.A595Trade.PriceLaw
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
  (P : Protocol r)

/-- 18.12.4, L596. P: the native legal settlement protocol and a separately asserted positive-scale learned quasilinear bundle order, 0<K<N. H: one actually offered price strictly inside the clearing interval, each actual execution preserves its strict seller and buyer bundle comparisons, and strict affordable native pair coverage lasts only through Q* sweeps. The price is supplied as an offered public ticket, never computed by a world reading private ranks. C: every executed sale goes directly from an excess lower holder to a missing top holder, holdings finish by Q*, gross executions equal Q*, the literal paid-price list is exactly Q* repetitions of that price, and each individual cash change is price times initial-minus-final unit holding. Thus the empirical price law is Dirac when Q*>0 and the record is empty when Q*=0. Comparisons on merely tested menus remain conditional on those tests. -/
@[clause "18.12" 4]
theorem result_18_12_4_L596 {K : ℕ} (hK : 0 < K) (hKN : K < N)
    (ω : Ω) (hc : (P.initial ω).holders.card = K) (c b : ℕ → ℝ)
    (hcpos : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Set.Iio N)) (price : ℝ)
    (hprice : b (N - K - 1) < price ∧ price < b (N - K))
    (hp : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω, o.price = price)
    (hcomparison : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω,
      ∀ z, o.Legal (P.histories m ω) z →
      bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
        bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
      bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
        bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
    (hcover : ∀ m < missing (top N K) (P.initial ω).holders, P.PairCoverage m ω) :
    let Q := missing (top N K) (P.initial ω).holders
    P.holdings Q ω = top N K ∧ P.gross Q ω = Q ∧ P.prices Q ω = List.replicate Q price ∧
      (∀ i, (P.state Q ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)) ∧
      (0 < Q → empiricalPrice (P.prices Q ω) = Measure.dirac price) ∧
      (Q = 0 → P.prices Q ω = []) := by
  have h := P.learned_price_sweeps hK hKN ω hc c b hcpos hb price hprice hp hcomparison hcover
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_,?_⟩
  · intro hQ
    rw [h.2.2.1]
    exact empiricalPrice_replicate hQ price
  · intro hQ
    rw [h.2.2.1,hQ]
    rfl

end
end MindFormal.A595Trade
