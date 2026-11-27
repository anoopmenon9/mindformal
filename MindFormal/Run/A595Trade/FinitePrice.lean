import MindFormal.Run.A595Trade.Quantity
import MindFormal.Tools.A595Trade.Cost
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set Finset
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem cost_sweeps {C : ℕ → ℕ} (T : ℕ) (h0 : C 0 = T)
    (hc : ∀ j < T, C (j + 1) ≤ C j)
    (hd : ∀ j < T, C j ≠ 0 → C (j + 1) + 1 ≤ C j) : C T = 0 := by
  have hb : ∀ j ≤ T, C j + j ≤ T := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      have hi := ih (by omega)
      by_cases hz : C j = 0
      · have := hc j (by omega)
        omega
      · have := hd j (by omega) hz
        omega
  have := hb T le_rfl
  omega

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}

namespace Protocol
variable (P : Protocol r)

theorem quantity_prefix (target : Finset ℕ) (ω : Ω) (T : ℕ)
    (hd : ∀ m < T, ∀ o ∈ P.book m ω, ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val ∉ target ∧ o.buyer.val ∈ target) :
    P.gross T ω + missing target (P.holdings T ω) = missing target (P.holdings 0 ω) := by
  have hb : ∀ m ≤ T, P.gross m ω + missing target (P.holdings m ω) =
      missing target (P.holdings 0 ω) := by
    intro m hm
    induction m with
    | zero => simp [gross]
    | succ m ih =>
      have hi := ih (by omega)
      have hs := Ticket.direct_accounting (P.book m ω) (P.histories m ω) (P.state m ω)
        target (hd m (by omega))
      change P.gross m ω + _ + missing target (Ticket.run _ _ _).holders = _
      change P.gross m ω + missing target (P.state m ω).holders = _ at hi
      omega
  exact hb T le_rfl

theorem prices_prefix (price : ℝ) (ω : Ω) (T : ℕ)
    (hp : ∀ m < T, ∀ o ∈ P.book m ω, o.price = price) :
    P.prices T ω = List.replicate (P.gross T ω) price := by
  rw [← P.prices_length]
  apply List.eq_replicate_length.mpr
  have hb : ∀ m ≤ T, ∀ p ∈ P.prices m ω, p = price := by
    intro m hm
    induction m with
    | zero => simp [prices]
    | succ m ih =>
      intro p hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact ih (by omega) p hmem
      · exact Ticket.paidPrices_common _ _ _ price (hp m (by omega)) p hmem
  exact hb T le_rfl

theorem cash_prefix (price : ℝ) (ω : Ω) (T : ℕ)
    (hp : ∀ m < T, ∀ o ∈ P.book m ω, o.price = price) (i : Fin N) :
    (P.state T ω).cash i - (P.initial ω).cash i =
      price * (unitHolding (P.initial ω).holders i.val - unitHolding (P.holdings T ω) i.val) := by
  have hb : ∀ m ≤ T, (P.state m ω).cash i - (P.initial ω).cash i =
      price * (unitHolding (P.initial ω).holders i.val - unitHolding (P.holdings m ω) i.val) := by
    intro m hm
    induction m with
    | zero => simp [state, holdings]
    | succ m ih =>
      have hi := ih (by omega)
      have hs := Ticket.run_cash_flow (P.book m ω) (P.histories m ω) (P.state m ω)
        price (hp m (by omega)) i
      change (P.state (m + 1) ω).cash i - (P.state m ω).cash i =
        price * (unitHolding (P.holdings m ω) i.val -
          unitHolding (P.holdings (m + 1) ω) i.val) at hs
      linarith
  exact hb T le_rfl

theorem finite_price_sweeps {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K) (price : ℝ)
    (hp : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω, o.price = price)
    (hd : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (hcover : ∀ m < missing (top N K) (P.initial ω).holders, P.PairCoverage m ω) :
    let Q := missing (top N K) (P.initial ω).holders
    P.holdings Q ω = top N K ∧ P.gross Q ω = Q ∧
      P.prices Q ω = List.replicate Q price ∧
      (∀ i, (P.state Q ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)) := by
  let Q := missing (top N K) (P.initial ω).holders
  have ho : ∀ m < Q, ∀ o ∈ P.book m ω, ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val < o.buyer.val := by
    intro m hm o hom z hl
    obtain ⟨hs,hb⟩ := hd m hm o hom z hl
    have hbt := mem_Ico.mp hb
    have hst : o.seller.val < N - K := by
      by_contra hn
      exact hs (mem_Ico.mpr ⟨by omega, o.seller.isLt⟩)
    omega
  have ha (m : ℕ) (hm : m < Q) := Ticket.direct_accounting
    (P.book m ω) (P.histories m ω) (P.state m ω) (top N K) (hd m hm)
  have hz : missing (top N K) (P.holdings Q ω) = 0 := by
    apply cost_sweeps (C := fun m ↦ missing (top N K) (P.holdings m ω)) Q rfl
    · intro m hm
      have hs := ha m hm
      change _ + missing (top N K) (P.holdings (m + 1) ω) =
        missing (top N K) (P.holdings m ω) at hs
      omega
    · intro m hm hn
      have hnt : P.holdings m ω ≠ top N K := by
        intro ht
        exact hn (by simp [ht, missing])
      have hmove := P.pair_coverage_progress hK ((P.conservation m ω).1.trans hc)
        hnt (hcover m hm) (ho m hm)
      have hcount : Ticket.executionCount (P.book m ω) (P.histories m ω) (P.state m ω) ≠ 0 := by
        intro he
        exact hmove (congrArg Ledger.holders (Ticket.no_execution _ _ _ he))
      have hs := ha m hm
      change _ + missing (top N K) (P.holdings (m + 1) ω) =
        missing (top N K) (P.holdings m ω) at hs
      omega
  have ht := (missing_zero_iff ((P.conservation Q ω).1.trans (hc.trans (top_card hK).symm))).mp hz
  have hg := P.quantity_prefix (top N K) ω Q hd
  rw [ht] at hg
  have hg' : P.gross Q ω = Q := by simpa [missing, Q, holdings, state] using hg
  refine ⟨ht,hg',?_,?_⟩
  · simpa only [hg'] using P.prices_prefix price ω Q hp
  · intro i
    simpa only [ht] using P.cash_prefix price ω Q hp i

theorem learned_price_sweeps {K : ℕ} (hK : 0 < K) (hKN : K < N)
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
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)) := by
  apply P.finite_price_sweeps hKN.le ω hc price hp _ hcover
  intro m hm o hom z hl
  have hcomp := hcomparison m hm o hom z hl
  have hs := (bundle_gains (c o.seller.val) (b o.seller.val) (z.cash o.seller)
    o.price (hcpos _ o.seller.isLt)).2.2.2.mp hcomp.1
  have ht := (bundle_gains (c o.buyer.val) (b o.buyer.val) (z.cash o.buyer)
    o.price (hcpos _ o.buyer.isLt)).2.2.1.mp hcomp.2
  rw [hp m hm o hom] at hs ht
  exact common_price_direct hK hKN hb hprice o.seller.isLt o.buyer.isLt ⟨hs,ht⟩

end Protocol
end
end MindFormal.A595Trade
