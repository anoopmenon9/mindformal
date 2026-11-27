import MindFormal.Run.ActionHistory
set_option linter.style.header false

namespace MindFormal.Bilateral
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable

variable {A P : Type*} [DecidableEq A] {N : A → ℕ}

/-- The priced bilateral offer is seller, buyer and represented grid label. -/
abbrev Offer (A P : Type*) := A × A × P

/-- Physical units and nominal cash, separate from all value coordinates. -/
abbrev Ledger (A : Type*) := (A → ℕ) × (A → ℝ)

/-- The taught acceptance label is read only from the first recorded act.
An empty first slot is a refusal/default, never an acceptance. -/
def firstAccepts (accept : Fin (N a) → Bool) (h : FiniteActionHistory (Fin (N a))) : Bool :=
  match (h.val 0).2 with
  | .inl c => accept c
  | .inr _ => false

omit [DecidableEq A] in
theorem firstAccepts_absent (accept : Fin (N a) → Bool)
    (h : FiniteActionHistory (Fin (N a))) (absent : (h.val 0).2 = .inr ()) :
    firstAccepts accept h = false := by simp only [firstAccepts, absent]

/-- Feasibility is computed from ownership and buyer cash, not supplied
as an arbitrary Boolean mark. No acceptance probabilities are multiplied. -/
def Executes (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : Prop :=
  firstAccepts (accept offer.1) (history offer.1) = true ∧
    firstAccepts (accept offer.2.1) (history offer.2.1) = true ∧
      1 ≤ ledger.1 offer.1 ∧ price offer.2.2 ≤ ledger.2 offer.2.1

/-- The institution's one-unit ownership/cash bookkeeping. Only the two
actual acceptances and computed feasibility enable the update. -/
def settle (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : Ledger A :=
  if Executes price offer ledger accept history then
    (Function.update (Function.update ledger.1 offer.1 (ledger.1 offer.1 - 1))
      offer.2.1 (ledger.1 offer.2.1 + 1),
     Function.update (Function.update ledger.2 offer.1 (ledger.2 offer.1 + price offer.2.2))
      offer.2.1 (ledger.2 offer.2.1 - price offer.2.2))
  else ledger

/-- Paid-price mark, retaining every refusal, timeout and infeasible offer
as absence. It does not by itself install this ledger in a coupled world. -/
def paidPrice (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a))) : Option P :=
  if Executes price offer ledger accept history then some offer.2.2 else none

/-- The concrete transfer is exactly (-1,+1,+p,-p) when enabled. Distinct
seller and buyer are part of a bilateral offer's primitive specification. -/
theorem settle_transfer (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a)))
    (distinct : offer.1 ≠ offer.2.1) (executes : Executes price offer ledger accept history) :
    let next := settle price offer ledger accept history
    next.1 offer.1 = ledger.1 offer.1 - 1 ∧
      next.1 offer.2.1 = ledger.1 offer.2.1 + 1 ∧
      next.2 offer.1 = ledger.2 offer.1 + price offer.2.2 ∧
      next.2 offer.2.1 = ledger.2 offer.2.1 - price offer.2.2 := by
  simp [settle, executes, Function.update_of_ne distinct]

/-- A failed acceptance or feasibility test changes no ledger coordinate
and produces no paid price. -/
theorem settle_refused (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a)))
    (refused : ¬Executes price offer ledger accept history) :
    settle price offer ledger accept history = ledger ∧
      paidPrice price offer ledger accept history = none := by
  simp [settle, paidPrice, refused]

/-- Every bystander's ownership and cash are unchanged by the transfer.
Their physical I–V dynamics are not frozen by this bookkeeping statement. -/
theorem settle_bystander (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a)))
    (a : A) (notSeller : a ≠ offer.1) (notBuyer : a ≠ offer.2.1) :
    (settle price offer ledger accept history).1 a = ledger.1 a ∧
      (settle price offer ledger accept history).2 a = ledger.2 a := by
  unfold settle
  split <;> simp [Function.update_of_ne notSeller, Function.update_of_ne notBuyer]

/-- Feasible execution conserves the pair's units and cash and preserves
nonnegative cash when the represented price and entering cash are nonnegative.
No replenishment or primary value of nominal money is inferred. -/
theorem settle_feasible (price : P → ℝ) (offer : Offer A P) (ledger : Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (history : (a : A) → FiniteActionHistory (Fin (N a)))
    (distinct : offer.1 ≠ offer.2.1) (nonnegative : ∀ a, 0 ≤ ledger.2 a)
    (priceNonnegative : 0 ≤ price offer.2.2) :
    let next := settle price offer ledger accept history
    next.1 offer.1 + next.1 offer.2.1 = ledger.1 offer.1 + ledger.1 offer.2.1 ∧
      next.2 offer.1 + next.2 offer.2.1 = ledger.2 offer.1 + ledger.2 offer.2.1 ∧
      ∀ a, 0 ≤ next.2 a := by
  dsimp only
  by_cases he : Executes price offer ledger accept history
  · obtain ⟨hs, hb, hms, hmb⟩ := settle_transfer price offer ledger accept history distinct he
    refine ⟨?_, ?_, ?_⟩
    · rw [hs, hb]; have hu := he.2.2.1; omega
    · rw [hms, hmb]; ring
    · intro a
      by_cases ha : a = offer.1
      · subst a; rw [hms]; exact add_nonneg (nonnegative _) priceNonnegative
      · by_cases hb' : a = offer.2.1
        · subst a; rw [hmb]; exact sub_nonneg.mpr he.2.2.2
        · rw [(settle_bystander price offer ledger accept history a ha hb').2]
          exact nonnegative a
  · rw [(settle_refused price offer ledger accept history he).1]
    exact ⟨rfl, rfl, nonnegative⟩

end
end MindFormal.Bilateral
