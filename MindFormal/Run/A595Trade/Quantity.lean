import MindFormal.Run.A595Trade.CommonPrice
import MindFormal.Tools.A595Trade.Quantities
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set Finset
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace Ticket
variable {N : ℕ} {M : Fin N → ℕ}

theorem no_execution (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (hz : executionCount offers h s = 0) : run offers h s = s := by
  induction offers generalizing s with
  | nil => rfl
  | cons o os ih =>
    by_cases hl : o.Legal h s
    · simp only [executionCount, hl, ite_true] at hz
      omega
    · have hs : o.settle h s = s := by simp only [settle, hl, dite_false]
      simp only [executionCount, hl, ite_false, zero_add, hs] at hz
      simpa only [run, List.foldl_cons, hs] using ih s hz

end Ticket

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}

namespace Protocol
variable (P : Protocol r)

def gross : ℕ → Ω → ℕ
  | 0, _ => 0
  | m+1, ω => gross m ω +
      Ticket.executionCount (P.book m ω) (P.histories m ω) (P.state m ω)

def prices : ℕ → Ω → List ℝ
  | 0, _ => []
  | m+1, ω => prices m ω ++
      Ticket.paidPrices (P.book m ω) (P.histories m ω) (P.state m ω)

theorem quantity_accounting (target : Finset ℕ) (ω : Ω)
    (hdirect : ∀ m o, o ∈ P.book m ω → ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val ∉ target ∧ o.buyer.val ∈ target) (m : ℕ) :
    P.gross m ω + missing target (P.holdings m ω) = missing target (P.holdings 0 ω) := by
  induction m with
  | zero => simp [gross]
  | succ m ih =>
    have h := Ticket.direct_accounting (P.book m ω) (P.histories m ω) (P.state m ω)
      target (hdirect m)
    change P.gross m ω + _ + missing target (Ticket.run _ _ _).holders = _
    change P.gross m ω + missing target (P.state m ω).holders = _ at ih
    omega

theorem prices_length (m : ℕ) (ω : Ω) : (P.prices m ω).length = P.gross m ω := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prices, List.length_append, ih, Ticket.paidPrices_length, gross]

theorem prices_common (price : ℝ) (ω : Ω)
    (hp : ∀ m o, o ∈ P.book m ω → o.price = price) (m : ℕ) :
    P.prices m ω = List.replicate (P.gross m ω) price := by
  rw [← P.prices_length]
  apply List.eq_replicate_length.mpr
  induction m with
  | zero => simp [prices]
  | succ m ih =>
    intro p hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih p hm
    · exact Ticket.paidPrices_common _ _ _ price (hp m) p hm

theorem cash_flow (price : ℝ) (ω : Ω)
    (hp : ∀ m o, o ∈ P.book m ω → o.price = price) (m : ℕ) (i : Fin N) :
    (P.state m ω).cash i - (P.initial ω).cash i =
      price * (unitHolding (P.initial ω).holders i.val - unitHolding (P.holdings m ω) i.val) := by
  induction m with
  | zero => simp [state, holdings]
  | succ m ih =>
    have h := Ticket.run_cash_flow (P.book m ω) (P.histories m ω) (P.state m ω)
      price (hp m) i
    change (P.state (m+1) ω).cash i - (P.state m ω).cash i =
      price * (unitHolding (P.holdings m ω) i.val -
        unitHolding (P.holdings (m+1) ω) i.val) at h
    linarith

/-- Complete affordable native sweeps finish within the number of missing
top holders. The endpoint is derived from the same actual quote and assent
margins as the general route. The record is exactly a repeated paid price;
its normalized law is a Dirac mass when the repetition count is positive. -/
theorem common_price_sweeps {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K) (price : ℝ)
    (hp : ∀ m o, o ∈ P.book m ω → o.price = price)
    (hd : ∀ m o, o ∈ P.book m ω → ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (hcover : ∀ m, P.PairCoverage m ω) :
    let Q := missing (top N K) (P.initial ω).holders
    P.holdings Q ω = top N K ∧ P.gross Q ω = Q ∧
      P.prices Q ω = List.replicate Q price ∧
      (∀ i, (P.state Q ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)) := by
  let Q := missing (top N K) (P.initial ω).holders
  have ho : ∀ m o, o ∈ P.book m ω → ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val < o.buyer.val := by
    intro m o hm z hl
    obtain ⟨hs, hb⟩ := hd m o hm z hl
    have hb' := Finset.mem_Ico.mp hb
    have hs' : o.seller.val < N-K := by
      by_contra hn
      exact hs (Finset.mem_Ico.mpr ⟨by omega, o.seller.isLt⟩)
    omega
  have hr := P.rank_route hK ω hc ho
  have ha (m : ℕ) := Ticket.direct_accounting (P.book m ω) (P.histories m ω)
    (P.state m ω) (top N K) (hd m)
  have ht : P.holdings Q ω = top N K := by
    apply quantity_sweeps (fun m ↦ (P.conservation m ω).1.trans hc) ?_
      (fun m hm ↦ rankRoute_no_departure hr hm) hK
    intro m hn
    have hc' := P.pair_coverage_progress hK (hr.1 m).1 hn (hcover m) (ho m)
    have hnz : Ticket.executionCount (P.book m ω) (P.histories m ω) (P.state m ω) ≠ 0 := by
      intro hz
      exact hc' (congrArg Ledger.holders (Ticket.no_execution _ _ _ hz))
    have hb := ha m
    change _ + missing (top N K) (P.holdings (m+1) ω) =
      missing (top N K) (P.holdings m ω) at hb
    omega
  have hg : P.gross Q ω = Q := by
    have h := P.quantity_accounting (top N K) ω hd Q
    rw [ht] at h
    change P.gross Q ω + missing (top N K) (top N K) = Q at h
    simpa [missing] using h
  refine ⟨ht, hg, ?_, ?_⟩
  · simpa only [hg] using P.prices_common price ω hp Q
  · intro i
    simpa only [ht] using P.cash_flow price ω hp Q i

end Protocol
end
end MindFormal.A595Trade
