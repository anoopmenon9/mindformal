import MindFormal.Tools.AstraTrade.Rank
set_option linter.style.header false

/-! Mechanical settlement of one good and nominal cash. Assents are input
marks here; the Run layer computes them from both first eligible native acts.
The mechanism checks capacity and funds and never sees the reference order. -/

namespace MindFormal.AstraTrade
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure Ledger (N : ℕ) where
  owners : Finset (Fin N)
  cash : Fin N → ℝ

structure Ticket (N : ℕ) where
  seller : Fin N
  buyer : Fin N
  price : ℝ
  assents : Prop

namespace Ticket
variable {N : ℕ} (o : Ticket N) (s : Ledger N)

def Eligible : Prop := o.seller ∈ s.owners ∧ o.buyer ∉ s.owners ∧
  0 ≤ o.price ∧ o.price ≤ s.cash o.buyer

def Executes : Prop := o.Eligible s ∧ o.assents

def transfer : Ledger N :=
  ⟨replaceOwner s.owners o.seller o.buyer,
    fun a ↦ s.cash a + (if a = o.seller then o.price else 0) -
      (if a = o.buyer then o.price else 0)⟩

def settle : Ledger N := if o.Executes s then o.transfer s else s

theorem settle_card : (o.settle s).owners.card = s.owners.card := by
  unfold settle
  split_ifs with he
  · exact replace_card he.1.1 he.1.2.1
  · rfl

theorem settle_cash : (∑ a, (o.settle s).cash a) = ∑ a, s.cash a := by
  unfold settle
  split_ifs
  · simp [transfer, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · rfl

theorem settle_funded (hs : ∀ a, 0 ≤ s.cash a) : ∀ a, 0 ≤ (o.settle s).cash a := by
  intro a
  unfold settle
  split_ifs with he
  · have hne : o.seller ≠ o.buyer := fun h ↦ he.1.2.1 (h ▸ he.1.1)
    by_cases ha : a = o.seller
    · subst a
      simpa [transfer, hne] using add_nonneg (hs o.seller) he.1.2.2.1
    · by_cases hb : a = o.buyer
      · subst a
        simpa [transfer, Ne.symm hne] using sub_nonneg.mpr he.1.2.2.2
      · simpa [transfer, ha, hb] using hs a
  · exact hs a

theorem settle_rank (hi : o.Executes s → o.seller < o.buyer) :
    rankSum s.owners ≤ rankSum (o.settle s).owners := by
  unfold settle
  split_ifs with he
  · exact (replace_improves he.1.1 he.1.2.1 (hi he)).le
  · exact le_rfl

theorem settle_eq_of_rank (hi : o.Executes s → o.seller < o.buyer)
    (heq : rankSum (o.settle s).owners = rankSum s.owners) : o.settle s = s := by
  by_cases he : o.Executes s
  · have hh := replace_improves he.1.1 he.1.2.1 (hi he)
    simp only [settle, he, ite_true, transfer] at heq
    omega
  · simp [settle, he]

theorem settle_top (hi : o.Executes s → o.seller < o.buyer) (ht : Top s.owners) :
    o.settle s = s := by
  have hn : ¬o.Executes s := fun he ↦ (not_lt_of_ge (ht _ he.1.1 _ he.1.2.1)) (hi he)
  simp [settle, hn]

end Ticket

def run {N : ℕ} (book : List (Ticket N)) (s : Ledger N) : Ledger N :=
  book.foldl (fun s o ↦ o.settle s) s

/-- A certificate is checked at each actual entering ledger, including all
earlier payments in this list; it is not a condition on an initial budget. -/
def Improving {N : ℕ} : List (Ticket N) → Ledger N → Prop
  | [], _ => True
  | o :: os, s => (o.Executes s → o.seller < o.buyer) ∧ Improving os (o.settle s)

theorem run_append {N : ℕ} (before after : List (Ticket N)) (s : Ledger N) :
    run (before ++ after) s = run after (run before s) := List.foldl_append

theorem improving_of_prefix {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (h : ∀ before o after, book = before ++ o :: after →
      o.Executes (run before s) → o.seller < o.buyer) : Improving book s := by
  induction book generalizing s with
  | nil => trivial
  | cons o os ih =>
    refine ⟨h [] o os rfl, ih ?_⟩
    intro before p after he
    exact h (o :: before) p after (by simp only [he, List.cons_append])

theorem run_idle {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (h : ∀ o ∈ book, ¬o.Executes s) : run book s = s := by
  induction book with
  | nil => rfl
  | cons o os ih =>
    have he : o.settle s = s := by simp [Ticket.settle, h o (by simp)]
    change run os (o.settle s) = s
    rw [he]
    exact ih (fun p hp ↦ h p (List.mem_cons_of_mem o hp))

theorem run_card {N : ℕ} (book : List (Ticket N)) (s : Ledger N) :
    (run book s).owners.card = s.owners.card := by
  induction book generalizing s with
  | nil => rfl
  | cons o os ih => exact (ih (o.settle s)).trans (o.settle_card s)

theorem run_cash {N : ℕ} (book : List (Ticket N)) (s : Ledger N) :
    (∑ a, (run book s).cash a) = ∑ a, s.cash a := by
  induction book generalizing s with
  | nil => rfl
  | cons o os ih => exact (ih (o.settle s)).trans (o.settle_cash s)

theorem run_funded {N : ℕ} (book : List (Ticket N)) (s : Ledger N)
    (hs : ∀ a, 0 ≤ s.cash a) : ∀ a, 0 ≤ (run book s).cash a := by
  induction book generalizing s with
  | nil => exact hs
  | cons o os ih => exact ih (o.settle s) (o.settle_funded s hs)

theorem run_rank {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (hi : Improving book s) : rankSum s.owners ≤ rankSum (run book s).owners := by
  induction book generalizing s with
  | nil => exact le_rfl
  | cons o os ih => exact (o.settle_rank s hi.1).trans (ih hi.2)

theorem run_top {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (hi : Improving book s) (ht : Top s.owners) : run book s = s := by
  induction book generalizing s with
  | nil => rfl
  | cons o os ih =>
    change (o.Executes s → o.seller < o.buyer) ∧ Improving os (o.settle s) at hi
    have he := o.settle_top s hi.1 ht
    change run os (o.settle s) = s
    rw [he] at hi ⊢
    exact ih hi.2 ht

/-- Equal endpoint potential forces every settlement to be the identity.
This is the no-trade-sweep step, proved rather than supplied as progress. -/
theorem run_quiet {N : ℕ} {book : List (Ticket N)} {s : Ledger N}
    (hi : Improving book s) (he : rankSum (run book s).owners = rankSum s.owners) :
    run book s = s ∧ ∀ o ∈ book, ¬o.Executes s := by
  induction book generalizing s with
  | nil => exact ⟨rfl, by simp⟩
  | cons o os ih =>
    change (o.Executes s → o.seller < o.buyer) ∧ Improving os (o.settle s) at hi
    have h0 := o.settle_rank s hi.1
    have h1 := run_rank hi.2
    have eqrank : rankSum (o.settle s).owners = rankSum s.owners := by
      change rankSum (run os (o.settle s)).owners = _ at he
      omega
    have eqs := o.settle_eq_of_rank s hi.1 eqrank
    have hn : ¬o.Executes s := by
      intro hx
      have hx' := replace_improves hx.1.1 hx.1.2.1 (hi.1 hx)
      simp only [Ticket.settle, hx, ite_true, Ticket.transfer] at eqrank
      omega
    change rankSum (run os (o.settle s)).owners = _ at he
    rw [eqs] at hi he
    obtain ⟨hr, hq⟩ := ih hi.2 he
    refine ⟨by change run os (o.settle s) = s; rw [eqs, hr], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hn
    · exact hq p hp

end
end MindFormal.AstraTrade
