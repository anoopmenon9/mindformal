import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Tools.A595Trade.Routes
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A finite-population, unit-capacity settlement interface. Quotes and both
assents are literal first native marks in complete histories. The world
checks ownership and funding and then performs only the declared transfer;
no private value, reference rank or agreement oracle enters settlement. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

structure Ledger (N : ℕ) where
  holders : Finset ℕ
  within : holders ⊆ Finset.range N
  cash : Fin N → ℝ

def cashTransfer {N : ℕ} (cash : Fin N → ℝ) (s b : Fin N) (price : ℝ) (i : Fin N) : ℝ :=
  cash i + (if i = s then price else 0) - (if i = b then price else 0)

theorem cashTransfer_sum {N : ℕ} (cash : Fin N → ℝ) (s b : Fin N) (price : ℝ) :
    ∑ i, cashTransfer cash s b price i = ∑ i, cash i := by
  simp [cashTransfer, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem cashTransfer_nonnegative {N : ℕ} {cash : Fin N → ℝ} {s b : Fin N} {price : ℝ}
    (hc : ∀ i, 0 ≤ cash i) (hp : 0 ≤ price) (hf : price ≤ cash b) :
    ∀ i, 0 ≤ cashTransfer cash s b price i := by
  intro i
  by_cases hi : i = b
  · subst i
    unfold cashTransfer
    rw [ite_eq_left rfl]
    split_ifs <;> linarith [hc b]
  · unfold cashTransfer
    rw [ite_eq_right hi]
    split_ifs <;> linarith [hc i]

structure Ticket {N : ℕ} (M : Fin N → ℕ) where
  seller : Fin N
  buyer : Fin N
  price : ℝ
  represented : Bool
  entry : ℝ
  quoteDeadline : ℝ
  assentEntry : ℝ
  deadline : ℝ≥0
  nativeQuote : Bool
  quoter : Fin N
  quoteIndex : ℕ
  quoteLabel : Fin (M quoter)
  sellerIndex : ℕ
  sellerLabel : Fin (M seller)
  buyerIndex : ℕ
  buyerLabel : Fin (M buyer)

abbrev Histories {N : ℕ} (M : Fin N → ℕ) := (a : Fin N) → FiniteActionHistory (Fin (M a))

def FirstMark {N : ℕ} {M : Fin N → ℕ} (h : Histories M) (a : Fin N)
    (index : ℕ) (label : Fin (M a)) (entry deadline : ℝ) : Prop :=
  entry ≤ ((h a).val index).1 ∧ ((h a).val index).1 ≤ deadline ∧
    ((h a).val index).2 = Sum.inl label ∧
      ∀ j, j < index → ((h a).val j).2 ≠ Sum.inr () → ((h a).val j).1 < entry

namespace Ticket
variable {N : ℕ} {M : Fin N → ℕ}

def Marks (o : Ticket M) (h : Histories M) : Prop :=
  (o.nativeQuote = true → FirstMark h o.quoter o.quoteIndex o.quoteLabel o.entry o.quoteDeadline) ∧
    (o.nativeQuote = true → o.quoteDeadline < o.assentEntry) ∧
    FirstMark h o.seller o.sellerIndex o.sellerLabel o.assentEntry o.deadline ∧
    FirstMark h o.buyer o.buyerIndex o.buyerLabel o.assentEntry o.deadline

def Legal (o : Ticket M) (h : Histories M) (s : Ledger N) : Prop :=
  o.represented = true ∧ 0 ≤ o.price ∧ o.seller.val ∈ s.holders ∧
    o.buyer.val ∉ s.holders ∧ o.price ≤ s.cash o.buyer ∧ o.Marks h

def settle (o : Ticket M) (h : Histories M) (s : Ledger N) : Ledger N :=
  if hl : o.Legal h s then
    { holders := transfer s.holders o.seller.val o.buyer.val
      within := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_range.mpr o.buyer.isLt
        · exact s.within (Finset.mem_of_mem_erase hi)
      cash := cashTransfer s.cash o.seller o.buyer o.price }
  else s

theorem settle_card (o : Ticket M) (h : Histories M) (s : Ledger N) :
    (o.settle h s).holders.card = s.holders.card := by
  unfold settle
  split_ifs with hl
  · exact transfer_card hl.2.2.1 hl.2.2.2.1
  · rfl

theorem settle_cash_sum (o : Ticket M) (h : Histories M) (s : Ledger N) :
    ∑ i, (o.settle h s).cash i = ∑ i, s.cash i := by
  unfold settle
  split_ifs
  · exact cashTransfer_sum _ _ _ _
  · rfl

theorem settle_funded (o : Ticket M) (h : Histories M) (s : Ledger N)
    (hc : ∀ i, 0 ≤ s.cash i) : ∀ i, 0 ≤ (o.settle h s).cash i := by
  unfold settle
  split_ifs with hl
  · exact cashTransfer_nonnegative hc hl.2.1 hl.2.2.2.2.1
  · exact hc

def run (offers : List (Ticket M)) (h : Histories M) (s : Ledger N) : Ledger N :=
  offers.foldl (fun s o ↦ o.settle h s) s

theorem run_conservation (offers : List (Ticket M)) (h : Histories M) (s : Ledger N) :
    (run offers h s).holders.card = s.holders.card ∧
      (∑ i, (run offers h s).cash i) = ∑ i, s.cash i := by
  induction offers generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    have hi := ih (o.settle h s)
    exact ⟨hi.1.trans (o.settle_card h s), hi.2.trans (o.settle_cash_sum h s)⟩

theorem run_funded (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (hc : ∀ i, 0 ≤ s.cash i) : ∀ i, 0 ≤ (run offers h s).cash i := by
  induction offers generalizing s with
  | nil => exact hc
  | cons o os ih => exact ih _ (o.settle_funded h s hc)

theorem settle_protected (o : Ticket M) (h : Histories M) (s : Ledger N)
    (hsign : o.Legal h s → o.seller.val < o.buyer.val) :
    (o.settle h s).holders = s.holders ∨ Improving N s.holders (o.settle h s).holders := by
  unfold settle
  split_ifs with hl
  · exact Or.inr ⟨_, hl.2.2.1, _, o.buyer.isLt, hl.2.2.2.1, hsign hl, rfl⟩
  · exact Or.inl rfl

theorem run_potential_ge (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (horder : ∀ o ∈ offers, ∀ z, o.Legal h z → o.seller.val < o.buyer.val) :
    potential s.holders ≤ potential (run offers h s).holders := by
  induction offers generalizing s with
  | nil => exact le_rfl
  | cons o os ih =>
    have ht := ih (o.settle h s) (fun t ht ↦ horder t (List.mem_cons_of_mem o ht))
    apply le_trans ?_ ht
    rcases o.settle_protected h s (horder o List.mem_cons_self s) with he | hi
    · exact le_of_eq (congrArg potential he).symm
    · obtain ⟨a, ha, b, _, hb, hab, he⟩ := hi
      rw [he]
      exact (transfer_improves ha hb hab).le

theorem run_no_transfer (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (horder : ∀ o ∈ offers, ∀ z, o.Legal h z → o.seller.val < o.buyer.val)
    (he : (run offers h s).holders = s.holders) :
    ∀ o ∈ offers, ¬ o.Legal h s := by
  induction offers generalizing s with
  | nil => simp
  | cons o os ih =>
    have htail := run_potential_ge os h (o.settle h s)
      (fun t ht ↦ horder t (List.mem_cons_of_mem o ht))
    have hnot : ¬ o.Legal h s := by
      intro hl
      have hinc := transfer_improves hl.2.2.1 hl.2.2.2.1
        (horder o List.mem_cons_self s hl)
      have hsettle : (o.settle h s).holders = transfer s.holders o.seller.val o.buyer.val := by
        simp only [settle, hl, dite_true]
      change potential (o.settle h s).holders ≤ potential (run (o :: os) h s).holders at htail
      rw [he, hsettle] at htail
      omega
    have hz : o.settle h s = s := by simp only [settle, hnot, dite_false]
    have he' : (run os h s).holders = s.holders := by
      simpa only [run, List.foldl_cons, hz] using he
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hnot
    · exact ih s (fun u hu ↦ horder u (List.mem_cons_of_mem o hu)) he' t ht

/-- Enumeration of pairs/prices is used only to find an actual legal ticket
when a complete sweep would otherwise remain stationary. -/
theorem sweep_progress (offers : List (Ticket M)) (h : Histories M) (s : Ledger N)
    (horder : ∀ o ∈ offers, ∀ z, o.Legal h z → o.seller.val < o.buyer.val)
    (hcoverage : ∃ o ∈ offers, o.Legal h s) :
    (run offers h s).holders ≠ s.holders := by
  intro he
  obtain ⟨o, ho, hl⟩ := hcoverage
  exact run_no_transfer offers h s horder he o ho hl

end Ticket

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def nativeHistories (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) : Histories M := fun a ↦ (r.records H ω a false).val

/-- A certificate supplies inequalities on the actual complete path.
Every output rival participates in RaceMargin, and earlier action indices
must already precede the encounter's entry. No emitted mark is supplied. -/
def FirstMargin (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (index : ℕ) (label : Fin (M a))
    (entry deadline : ℝ) : Prop :=
  ∃ lower upper, entry ≤ lower ∧ upper ≤ deadline ∧
    r.RaceMargin H ω a false index label lower upper ∧
    ∀ j, j < index → ((r.records H ω a false).val.val j).2 ≠ Sum.inr () →
      ((r.records H ω a false).val.val j).1 < entry

theorem FirstMargin.mark {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {ω : Ω} {a : Fin N} {index : ℕ} {label : Fin (M a)} {entry deadline : ℝ}
    (h : FirstMargin r H ω a index label entry deadline) :
    FirstMark (nativeHistories r H ω) a index label entry deadline := by
  obtain ⟨L, U, hL, hU, hrace, earlier⟩ := h
  obtain ⟨t, ht, he⟩ := hrace.native_mark r
  refine ⟨?_, ?_, ?_, earlier⟩
  · simpa only [nativeHistories, he] using hL.trans ht.1
  · simpa only [nativeHistories, he] using ht.2.trans hU
  · exact congrArg Prod.snd he

structure TicketMargins (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (o : Ticket M) : Prop where
  quote : o.nativeQuote = true → FirstMargin r H ω o.quoter o.quoteIndex o.quoteLabel
    o.entry o.quoteDeadline
  quoteBeforeAssent : o.nativeQuote = true →
    o.quoteDeadline < o.assentEntry
  seller : FirstMargin r H ω o.seller o.sellerIndex o.sellerLabel o.assentEntry o.deadline
  buyer : FirstMargin r H ω o.buyer o.buyerIndex o.buyerLabel o.assentEntry o.deadline

theorem TicketMargins.marks {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {ω : Ω} {o : Ticket M} (h : TicketMargins r H ω o) :
    o.Marks (nativeHistories r H ω) :=
  ⟨fun hq ↦ (h.quote hq).mark, h.quoteBeforeAssent, h.seller.mark, h.buyer.mark⟩

theorem TicketMargins.executes {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {ω : Ω} {o : Ticket M} (h : TicketMargins r H ω o)
    (s : Ledger N) (hrep : o.represented = true) (hp : 0 ≤ o.price)
    (hs : o.seller.val ∈ s.holders) (hb : o.buyer.val ∉ s.holders)
    (hf : o.price ≤ s.cash o.buyer) :
    (o.settle (nativeHistories r H ω) s).holders =
      transfer s.holders o.seller.val o.buyer.val := by
  simp only [Ticket.settle, show o.Legal (nativeHistories r H ω) s from
    ⟨hrep, hp, hs, hb, hf, h.marks⟩, dite_true]

end
end MindFormal.A595Trade
