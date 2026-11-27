import MindFormal.Run.A595Trade.Quantity
import MindFormal.Run.A595Trade.Finite
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Ticket
theorem rank_accounting {N : ℕ} {M : Fin N → ℕ}
    (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (ho : ∀ o ∈ offers, ∀ z, o.Legal h z → o.seller.val < o.buyer.val) :
    executionCount offers h s + potential s.holders ≤ potential (run offers h s).holders := by
  classical
  induction offers generalizing s with
  | nil => simp [executionCount, run]
  | cons o os ih =>
    have ht := ih (o.settle h s) (fun t ht ↦ ho t (List.mem_cons_of_mem o ht))
    by_cases hl : o.Legal h s
    · have hd := transfer_improves hl.2.2.1 hl.2.2.2.1 (ho o List.mem_cons_self s hl)
      have he : (o.settle h s).holders = transfer s.holders o.seller.val o.buyer.val := by
        simp only [settle, hl, dite_true]
      simp only [executionCount, hl, ite_true, run, List.foldl_cons]
      simp only [run] at ht
      rw [he] at ht
      omega
    · have he : o.settle h s = s := by simp only [settle, hl, dite_false]
      simpa only [executionCount, hl, ite_false, zero_add, run, List.foldl_cons, he] using ht
end Ticket

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

theorem gross_rank_bound {K T : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (ho : ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val) :
    P.gross T ω ≤ deficit N K (P.holdings 0 ω) ∧
      deficit N K (P.holdings 0 ω) ≤ K * (N - K) := by
  have hb : ∀ m ≤ T, P.gross m ω + potential (P.initial ω).holders ≤
      potential (P.holdings m ω) := by
    intro m hm
    induction m with
    | zero => simp [gross, holdings, state]
    | succ m ih =>
      have hi := ih (by omega)
      have hs := Ticket.rank_accounting (P.book m ω) (P.histories m ω) (P.state m ω)
        (ho m (by omega))
      change P.gross m ω + _ + _ ≤ _
      change _ + potential (P.holdings m ω) ≤ potential (P.holdings (m+1) ω) at hs
      omega
  have hv := potential_le_top hK ((P.conservation T ω).1.trans hc) (P.state T ω).within
  have hi := hb T le_rfl
  refine ⟨?_, deficit_bound hK hc⟩
  change P.gross T ω ≤ potential (top N K) - potential (P.initial ω).holders
  omega

theorem finite_sweep_bounds {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (ho : ∀ m < K * (N - K), ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m < K * (N - K), P.PairCoverage m ω) :
    P.holdings (K * (N - K)) ω = top N K ∧
      P.gross (K * (N - K)) ω ≤ K * (N - K) :=
  ⟨P.finite_uniform_sweeps hK ω hc ho hcover, (P.gross_rank_bound hK ω hc ho).1.trans
    (P.gross_rank_bound hK ω hc ho).2⟩
end Protocol
end
end MindFormal.A595Trade
