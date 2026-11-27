import MindFormal.Run.A595Trade.Protocol
import MindFormal.Tools.A595Trade.Clearing
set_option linter.style.header false

/-! Gross transfers and individual cash flows in the one actually offered
interior-price corner. This does not compute a price from private cutoffs. -/

namespace MindFormal.A595Trade
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def unitHolding (h : Finset ℕ) (i : ℕ) : ℝ := if i ∈ h then 1 else 0

namespace Ticket
variable {N : ℕ} {M : Fin N → ℕ}

def executionCount (offers : List (Ticket M)) (h : Histories M) : Ledger N → ℕ
  | s => match offers with
    | [] => 0
    | o :: os => (if o.Legal h s then 1 else 0) + executionCount os h (o.settle h s)

def paidPrices (offers : List (Ticket M)) (h : Histories M) (s : Ledger N) : List ℝ :=
  match offers with
  | [] => []
  | o :: os => (if o.Legal h s then [o.price] else []) ++ paidPrices os h (o.settle h s)

theorem paidPrices_length (offers : List (Ticket M)) (h : Histories M) (s : Ledger N) :
    (paidPrices offers h s).length = executionCount offers h s := by
  induction offers generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [paidPrices, List.length_append, executionCount, ih]
    split_ifs <;> rfl

theorem paidPrices_common (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (price : ℝ) (hp : ∀ o ∈ offers, o.price = price) :
    ∀ p ∈ paidPrices offers h s, p = price := by
  induction offers generalizing s with
  | nil => simp [paidPrices]
  | cons o os ih =>
    intro p hmem
    simp only [paidPrices, List.mem_append] at hmem
    rcases hmem with hm | hm
    · split_ifs at hm with hl
      · exact (List.mem_singleton.mp hm).trans (hp o List.mem_cons_self)
      · simp at hm
    · exact ih (o.settle h s) (fun t ht ↦ hp t (List.mem_cons_of_mem o ht)) p hm

theorem direct_accounting (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (target : Finset ℕ)
    (hdirect : ∀ o ∈ offers, ∀ z, o.Legal h z →
      o.seller.val ∉ target ∧ o.buyer.val ∈ target) :
    executionCount offers h s + missing target (run offers h s).holders =
      missing target s.holders := by
  induction offers generalizing s with
  | nil => simp [executionCount, run]
  | cons o os ih =>
    have ht := ih (o.settle h s) (fun t ht ↦ hdirect t (List.mem_cons_of_mem o ht))
    by_cases hl : o.Legal h s
    · have hs : (o.settle h s).holders = transfer s.holders o.seller.val o.buyer.val := by
        simp only [settle, hl, dite_true]
      have hd := missing_transfer (hdirect o List.mem_cons_self s hl).1
        hl.2.2.2.1 (hdirect o List.mem_cons_self s hl).2
      simp only [run, List.foldl_cons, executionCount, hl, ite_true] at *
      rw [hs] at ht
      omega
    · have hs : o.settle h s = s := by simp only [settle, hl, dite_false]
      simpa only [run, List.foldl_cons, executionCount, hl, ite_false, zero_add, hs] using ht

theorem settle_wealth (o : Ticket M) (h : Histories M) (s : Ledger N) (i : Fin N) :
    (o.settle h s).cash i + o.price * unitHolding (o.settle h s).holders i.val =
      s.cash i + o.price * unitHolding s.holders i.val := by
  by_cases hl : o.Legal h s
  · have hs := hl.2.2.1
    have hb := hl.2.2.2.1
    have hsb : o.seller ≠ o.buyer := by intro he; exact hb (he ▸ hs)
    simp only [settle, hl, dite_true]
    by_cases his : i = o.seller
    · subst i
      have hval : o.seller.val ≠ o.buyer.val := fun he ↦ hsb (Fin.ext he)
      simp [cashTransfer, unitHolding, transfer, hs, hsb, hval]
    · by_cases hib : i = o.buyer
      · subst i
        have hbs : o.buyer ≠ o.seller := Ne.symm hsb
        simp [cashTransfer, unitHolding, transfer, hb, hbs]
      · have hvs : i.val ≠ o.seller.val := fun he ↦ his (Fin.ext he)
        have hvb : i.val ≠ o.buyer.val := fun he ↦ hib (Fin.ext he)
        simp [cashTransfer, unitHolding, transfer, his, hib, hvs, hvb]
  · simp only [settle, hl, dite_false]

theorem run_cash_flow (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (price : ℝ) (hp : ∀ o ∈ offers, o.price = price) (i : Fin N) :
    (run offers h s).cash i - s.cash i =
      price * (unitHolding s.holders i.val - unitHolding (run offers h s).holders i.val) := by
  induction offers generalizing s with
  | nil => simp [run]
  | cons o os ih =>
    have ht := ih (o.settle h s) (fun t ht ↦ hp t (List.mem_cons_of_mem o ht))
    have hw := o.settle_wealth h s i
    rw [hp o List.mem_cons_self] at hw
    change (run os h (o.settle h s)).cash i - s.cash i = _
    change (run os h (o.settle h s)).cash i - (o.settle h s).cash i = _ at ht
    change _ = price * (unitHolding s.holders i.val -
      unitHolding (run os h (o.settle h s)).holders i.val)
    linarith

theorem common_price_completion (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (target : Finset ℕ) (price : ℝ) (hp : ∀ o ∈ offers, o.price = price)
    (hdirect : ∀ o ∈ offers, ∀ z, o.Legal h z →
      o.seller.val ∉ target ∧ o.buyer.val ∈ target)
    (ht : (run offers h s).holders = target) :
    executionCount offers h s = missing target s.holders ∧
      (∀ p ∈ paidPrices offers h s, p = price) ∧
      (∀ i, (run offers h s).cash i - s.cash i =
        price * (unitHolding s.holders i.val - unitHolding target i.val)) := by
  have ha := direct_accounting offers h s target hdirect
  rw [ht] at ha
  simp only [missing, sdiff_self] at ha
  exact ⟨ha, paidPrices_common offers h s price hp,
    fun i ↦ by simpa only [ht] using run_cash_flow offers h s price hp i⟩

end Ticket
end
end MindFormal.A595Trade
