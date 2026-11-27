import MindFormal.Tools.AstraTrade.Ledger
set_option linter.style.header false

/-! Complete sweeps reach the strict-order holders. Coverage here concerns
individual feasible assent tickets in a hypothetical quiet sweep. The Run
adapter derives it from fixed pair/price enumeration and native certificates.
No sweep-progress or endpoint premise occurs in the consumer contract. -/

namespace MindFormal.AstraTrade
noncomputable section

def QuietCoverage {N : ℕ} (book : List (Ticket N)) (s : Ledger N) : Prop :=
  ∀ seller ∈ s.owners, ∀ buyer, buyer ∉ s.owners → seller < buyer →
    rankSum (run book s).owners = rankSum s.owners →
    ∃ o ∈ book, o.seller = seller ∧ o.buyer = buyer ∧ o.Executes s

theorem sweep_progress {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (hi : Improving book s) (hc : QuietCoverage book s) (hn : ¬Top s.owners) :
    rankSum s.owners < rankSum (run book s).owners := by
  by_contra hh
  have he : rankSum (run book s).owners = rankSum s.owners :=
    le_antisymm (not_lt.mp hh) (run_rank hi)
  obtain ⟨seller, hs, buyer, hb, hsb⟩ := not_top hn
  obtain ⟨o, ho, _, _, hx⟩ := hc seller hs buyer hb hsb he
  exact (run_quiet hi he).2 o ho hx

def route {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N) : ℕ → Ledger N
  | 0 => initial
  | k + 1 => run (books k) (route books initial k)

theorem route_flatten {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N) (k : ℕ) :
    route books initial k = run ((List.range k).flatMap books) initial := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [route, ih, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, run_append]

theorem route_card {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N) (k : ℕ) :
    (route books initial k).owners.card = initial.owners.card := by
  induction k with
  | zero => rfl
  | succ k ih => exact (run_card _ _).trans ih

theorem route_cash {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N) (k : ℕ) :
    (∑ a, (route books initial k).cash a) = ∑ a, initial.cash a := by
  induction k with
  | zero => rfl
  | succ k ih => exact (run_cash _ _).trans ih

theorem route_funded {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N)
    (hf : ∀ a, 0 ≤ initial.cash a) (k : ℕ) : ∀ a, 0 ≤ (route books initial k).cash a := by
  induction k with
  | zero => exact hf
  | succ k ih => exact run_funded _ _ ih

def sweepBudget {N : ℕ} (initial : Ledger N) : ℕ :=
  initial.owners.card * (N - initial.owners.card)

theorem complete_sweeps {N : ℕ} (books : ℕ → List (Ticket N)) (initial : Ledger N)
    (hi : ∀ k < sweepBudget initial, Improving (books k) (route books initial k))
    (hc : ∀ k < sweepBudget initial, QuietCoverage (books k) (route books initial k)) :
    Top (route books initial (sweepBudget initial)).owners := by
  have hstep : ∀ k ≤ sweepBudget initial,
      Top (route books initial k).owners ∨
        rankBase initial.owners.card + k ≤ rankSum (route books initial k).owners := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr (by simpa [route] using (rank_bounds initial.owners).1)
    | succ k ihk =>
      intro hk
      have hlt : k < sweepBudget initial := by omega
      rcases ihk (by omega) with ht | hr
      · exact Or.inl (by simpa only [route, run_top (hi k hlt) ht] using ht)
      · by_cases ht : Top (route books initial k).owners
        · exact Or.inl (by simpa only [route, run_top (hi k hlt) ht] using ht)
        · have hp := sweep_progress (hi k hlt) (hc k hlt) ht
          exact Or.inr (by change _ ≤ rankSum (run _ _).owners; omega)
  rcases hstep (sweepBudget initial) le_rfl with ht | hr
  · exact ht
  · apply top_of_max_rank
    rw [route_card]
    exact hr

end
end MindFormal.AstraTrade
