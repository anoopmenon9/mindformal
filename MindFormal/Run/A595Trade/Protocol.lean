import MindFormal.Run.A595Trade.Ledger
import MindFormal.Tools.A595Trade.Blocks
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A common finite-population continuation consumes literal complete
native histories. Its settlement reads only public ticket/ledger data. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace Ticket
variable {N : ℕ} {M : Fin N → ℕ}

theorem run_rank_step (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    {K : ℕ} (hK : K ≤ N) (hc : s.holders.card = K)
    (horder : ∀ o ∈ offers, ∀ z, o.Legal h z → o.seller.val < o.buyer.val) :
    (run offers h s).holders = s.holders ∨
      deficit N K (run offers h s).holders + 1 ≤ deficit N K s.holders := by
  classical
  induction offers generalizing s with
  | nil => exact Or.inl rfl
  | cons o os ih =>
    have ht := ih (o.settle h s) ((o.settle_card h s).trans hc)
      (fun t ht ↦ horder t (List.mem_cons_of_mem o ht))
    by_cases hl : o.Legal h s
    · have hs : (o.settle h s).holders = transfer s.holders o.seller.val o.buyer.val := by
        simp only [settle, hl, dite_true]
      have hd := improving_transfer_deficit hK hc s.within hl.2.2.1 hl.2.2.2.1
        o.buyer.isLt (horder o List.mem_cons_self s hl)
      right
      change deficit N K (run os h (o.settle h s)).holders + 1 ≤ _
      rcases ht with he | ht
      · rw [he, hs]
        have := horder o List.mem_cons_self s hl
        omega
      · rw [hs] at ht
        have := horder o List.mem_cons_self s hl
        omega
    · have hs : o.settle h s = s := by simp only [settle, hl, dite_false]
      simpa only [run, List.foldl_cons, hs] using ht

end Ticket

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

structure Protocol (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J) where
  initial : Ω → Ledger N
  cut : ℕ → Ω → ℝ≥0
  cut_increasing : ∀ ω, StrictMono (fun m ↦ cut m ω)
  book : ℕ → Ω → List (Ticket M)

namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

def histories (m : ℕ) (ω : Ω) : Histories M := nativeHistories r (P.cut (m+1) ω) ω

def state : ℕ → Ω → Ledger N
  | 0, ω => P.initial ω
  | m+1, ω => Ticket.run (P.book m ω) (P.histories m ω) (state m ω)

def holdings (m : ℕ) (ω : Ω) : Finset ℕ := (P.state m ω).holders

theorem conservation (m : ℕ) (ω : Ω) :
    (P.holdings m ω).card = (P.initial ω).holders.card ∧
      (∑ i, (P.state m ω).cash i) = ∑ i, (P.initial ω).cash i := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have ht := Ticket.run_conservation (P.book m ω) (P.histories m ω) (P.state m ω)
    exact ⟨ht.1.trans ih.1, ht.2.trans ih.2⟩

theorem funded (m : ℕ) (ω : Ω) (hf : ∀ i, 0 ≤ (P.initial ω).cash i) :
    ∀ i, 0 ≤ (P.state m ω).cash i := by
  induction m with
  | zero => exact hf
  | succ m ih => exact Ticket.run_funded _ _ _ ih

theorem rank_route {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m o, o ∈ P.book m ω → ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val) :
    RankRoute N K (fun m ↦ P.holdings m ω) := by
  refine ⟨fun m ↦ ⟨((P.conservation m ω).1).trans hc, (P.state m ω).within⟩, ?_⟩
  intro m
  exact Ticket.run_rank_step _ _ _ hK (((P.conservation m ω).1).trans hc) (horder m)

/-- A complete sweep covers each improving pair by a represented funded
ticket with full native quote/assent margins. A stationary sweep cannot
have consumed an earlier budget, so this incoming coverage suffices. -/
def PairCoverage (m : ℕ) (ω : Ω) : Prop :=
  ∀ s b : Fin N, s.val ∈ P.holdings m ω → b.val ∉ P.holdings m ω → s < b →
    ∃ o ∈ P.book m ω, o.seller = s ∧ o.buyer = b ∧ o.represented = true ∧
      0 ≤ o.price ∧ o.price ≤ (P.state m ω).cash b ∧
        TicketMargins r (P.cut (m+1) ω) ω o

theorem pair_coverage_progress {K : ℕ} (hK : K ≤ N) {m : ℕ} {ω : Ω}
    (hc : (P.holdings m ω).card = K)
    (hn : P.holdings m ω ≠ top N K) (hcover : P.PairCoverage m ω)
    (horder : ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val) :
    P.holdings (m+1) ω ≠ P.holdings m ω := by
  obtain ⟨s, hs, b, hbt, _, hbh, hsb⟩ := missing_pair hK hc (P.state m ω).within hn
  let sf : Fin N := ⟨s, Finset.mem_range.mp ((P.state m ω).within hs)⟩
  let bf : Fin N := ⟨b, (Finset.mem_Ico.mp hbt).2⟩
  obtain ⟨o, ho, hos, hob, hrep, hp, hf, hm⟩ := hcover sf bf hs hbh hsb
  apply Ticket.sweep_progress _ _ _ horder
  refine ⟨o, ho, hrep, hp, ?_, ?_, ?_, hm.marks⟩
  · simpa only [hos, sf, holdings] using hs
  · simpa only [hob, bf, holdings] using hbh
  · simpa only [hob] using hf

theorem complete_sweeps {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m o, o ∈ P.book m ω → ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m, P.PairCoverage m ω) :
    ∃ m ≤ K*(N-K), P.holdings m ω = top N K := by
  have hr := P.rank_route hK ω hc horder
  have hp := rankRoute_sweeps hK hr (fun m hn ↦ P.pair_coverage_progress hK (hr.1 m).1 hn
    (hcover m) (horder m))
  exact ⟨_, hp.2, hp.1⟩

end Protocol
end
end MindFormal.A595Trade
