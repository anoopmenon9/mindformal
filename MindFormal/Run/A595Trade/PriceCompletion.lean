import MindFormal.Run.A595Trade.PriceWaiting
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
namespace Protocol
variable (P : Protocol r)

omit [IsProbabilityMeasure μ] in
theorem price_on_completion {K : ℕ} (ω : Ω) (price : ℝ)
    (hp : ∀ j o, o ∈ P.book j ω → o.price = price)
    (hd : ∀ j o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
      o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (m : ℕ) (ht : P.holdings m ω = top N K) :
    P.gross m ω = missing (top N K) (P.initial ω).holders ∧
      P.prices m ω = List.replicate (missing (top N K) (P.initial ω).holders) price ∧
      (∀ i, (P.state m ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)) := by
  have hg := P.quantity_accounting (top N K) ω hd m
  rw [ht] at hg
  have hg' : P.gross m ω = missing (top N K) (P.initial ω).holders := by
    simpa [missing, holdings, state] using hg
  refine ⟨hg',?_,?_⟩
  · simpa only [hg'] using P.prices_common price ω hp m
  · intro i
    simpa only [ht] using P.cash_flow price ω hp m i

theorem sparse_price_completion {K Q : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K) (price : ℝ)
    (hprice : ∀ j ω o, o ∈ P.book j ω → o.price = price)
    (hd : ∀ j ω o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
      o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (hQ : ∀ ω, P.missingCost K 0 ω = Q)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
    (hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
      μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) :
    (∀ᵐ ω ∂μ, ∃ m, P.holdings m ω = top N K ∧ P.gross m ω = Q ∧
      P.prices m ω = List.replicate Q price ∧
      (∀ i, (P.state m ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val))) ∧
    (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
      ENNReal.ofReal ((Q : ℝ) / p) := by
  have hb := P.price_expected hK hc hd (.of_forall hQ) past hsub hu hm hp hl
  refine ⟨?_,hb⟩
  have hmeas : Measurable (SparseAgreement.extendedWait
      (fun j ↦ {ω | P.holdings j ω ≠ top N K})) := by
    exact Measurable.tsum (fun j ↦ measurable_const.indicator (hsub j _ (hu j)))
  have hfinite := ae_lt_top hmeas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  filter_upwards [hfinite] with ω hω
  have hex : ∃ m, P.holdings m ω = top N K := by
    by_contra hn
    have hh : SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω = ⊤ := by
      simp only [SparseAgreement.extendedWait, Set.indicator_of_mem
        (show ω ∈ {ω | P.holdings _ ω ≠ top N K} from fun ht ↦ hn ⟨_,ht⟩),
        ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    exact (ne_of_lt hω) hh
  obtain ⟨m,ht⟩ := hex
  have haccount := P.price_on_completion ω price (fun j ↦ hprice j ω) (fun j ↦ hd j ω) m ht
  have hQ' : missing (top N K) (P.initial ω).holders = Q := hQ ω
  exact ⟨m,ht,by simpa only [hQ'] using haccount⟩

theorem learned_sparse_price_completion {K Q : ℕ} (hK : 0 < K) (hKN : K < N)
    (c b : ℕ → ℝ) (hcpos : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Iio N))
    (hc : ∀ ω, (P.initial ω).holders.card = K) (price : ℝ)
    (hinterior : b (N - K - 1) < price ∧ price < b (N - K))
    (hprice : ∀ j ω o, o ∈ P.book j ω → o.price = price)
    (hcomparison : ∀ j ω o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
      bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
        bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
      bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
        bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
    (hQ : ∀ ω, P.missingCost K 0 ω = Q)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
    (hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
      μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) :
    (∀ᵐ ω ∂μ, ∃ m, P.holdings m ω = top N K ∧ P.gross m ω = Q ∧
      P.prices m ω = List.replicate Q price ∧
      (∀ i, (P.state m ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val))) ∧
    (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
      ENNReal.ofReal ((Q : ℝ) / p) := by
  apply P.sparse_price_completion hKN.le hc price hprice _ hQ past hsub hu hm hp hl
  intro j ω o ho z hz
  have hcomp := hcomparison j ω o ho z hz
  have hs := (bundle_gains (c o.seller.val) (b o.seller.val) (z.cash o.seller)
    o.price (hcpos _ o.seller.isLt)).2.2.2.mp hcomp.1
  have ht := (bundle_gains (c o.buyer.val) (b o.buyer.val) (z.cash o.buyer)
    o.price (hcpos _ o.buyer.isLt)).2.2.1.mp hcomp.2
  rw [hprice j ω o ho] at hs ht
  exact common_price_direct hK hKN hb hinterior o.seller.isLt o.buyer.isLt ⟨hs,ht⟩

end Protocol
end
end MindFormal.A595Trade
