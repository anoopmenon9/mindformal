import MindFormal.Run.A595Trade.Construction
import MindFormal.Run.A595Trade.CommonPrice
import MindFormal.Run.MarkedRows
import MindFormal.Tools.A617Market.FiniteLaw

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N K : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem nativeHistories_measurable
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0) :
    Measurable (nativeHistories r H) := by
  apply Measurable.of_eval
  intro a
  exact measurable_subtype_coe.comp
    (((measurable_pi_apply false).comp ((measurable_pi_apply a).comp
      ((r.measurable_records H).mono (ℱ.le H) le_rfl))))

/-- Paid prices are computed by the same sequential feasible ledger that
drives sensory returns. In particular an unpaid quote is not a price mark. -/
theorem paidPrices_read_measurable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {h : Ξ → Histories M} (hh : Measurable h) (offers : List (Ticket M)) (s : Ledger N)
    (f : List ℝ → E) : Measurable (fun x ↦ f (Ticket.paidPrices offers (h x) s)) := by
  induction offers generalizing s f with
  | nil => simpa only [Ticket.paidPrices] using (measurable_const (a := f []))
  | cons o os ih =>
    let settled : Ledger N := ⟨transfer s.holders o.seller.val o.buyer.val, by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_range.mpr o.buyer.isLt
      · exact s.within (Finset.mem_of_mem_erase hi),
        cashTransfer s.cash o.seller o.buyer o.price⟩
    have he : (fun x ↦ f (Ticket.paidPrices (o::os) (h x) s))=
        fun x ↦ if o.Legal (h x) s then f (o.price::Ticket.paidPrices os (h x) settled)
          else f (Ticket.paidPrices os (h x) s) := by
      funext x
      simp only [Ticket.paidPrices,Ticket.settle]
      split_ifs <;> simp only [List.singleton_append,List.nil_append] ; rfl
    rw [he]
    exact Measurable.ite (o.legal_measurableSet hh s)
      (ih settled (fun ps ↦ f (o.price::ps))) (ih s f)

def priceMark (o : Ticket M) (index : Fin K) (s : Ledger N)
    (h : Histories M) : Option (Fin K) := if o.Legal h s then some index else none

theorem priceMark_some_iff (o : Ticket M) (index j : Fin K) (s : Ledger N) (h : Histories M) :
    priceMark o index s h=some j ↔ o.Legal h s ∧ index=j := by
  unfold priceMark
  split_ifs <;> simp_all

theorem priceMark_none_iff (o : Ticket M) (index : Fin K) (s : Ledger N) (h : Histories M) :
    priceMark o index s h=none ↔ ¬o.Legal h s := by
  unfold priceMark
  split_ifs <;> simp_all

theorem priceMark_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) (o : Ticket M) (index : Fin K) (s : Ledger N) :
    Measurable (fun x ↦ priceMark o index s (h x)) :=
  Measurable.ite (o.legal_measurableSet hh s) measurable_const measurable_const

section Law
variable [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]
  (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)

def nativePriceMass (H : ℝ≥0) (o : Ticket M) (index : Fin K) (s : Ledger N) :
    MarkedMass (Option (Fin K)) :=
  MarkedMass.ofLaw μ (fun ω ↦ priceMark o index s (nativeHistories r H ω))
    (priceMark_measurable (nativeHistories_measurable r H) o index s)

/-- Conditional rows are regular conditional laws of actual marks. The
retained entering coordinate can include all mental states, releases,
unfinished pulses, inventory, balances and any required history. -/
def nativePriceKernel (enter : Ω → X) (H : ℝ≥0) (o : Ticket M) (index : Fin K) (s : Ledger N) :
    Kernel X (Option (Fin K)) :=
  encounterKernel μ enter (fun ω ↦ priceMark o index s (nativeHistories r H ω))

def priceRow (enter : Ω → X) (H : ℝ≥0) (o : Ticket M) (index : Fin K) (s : Ledger N)
    (ok : Option (Fin K) → Bool) (x : X) : ℝ :=
  ∫ z, if ok z then (1:ℝ) else 0 ∂nativePriceKernel r enter H o index s x

theorem nativePrice_accepted_eq_row (enter : Ω → X) (he : Measurable enter)
    (H : ℝ≥0) (o : Ticket M) (index : Fin K) (s : Ledger N)
    (ok : Option (Fin K) → Bool) :
    (nativePriceMass r H o index s).accepted ok=
      ∫ x, priceRow r enter H o index s ok x ∂μ.map enter := by
  let mark := fun ω ↦ priceMark o index s (nativeHistories r H ω)
  have hm : Measurable mark := priceMark_measurable (nativeHistories_measurable r H) o index s
  let f : Option (Fin K) → ℝ := fun z ↦ if ok z then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  have hi : Integrable (fun ω ↦ f (mark ω)) μ := Integrable.of_bound
    (hf.comp hm).aestronglyMeasurable 1 (.of_forall fun ω ↦ by dsimp [f]; split_ifs <;> norm_num)
  have hc := encounter_conditional_read μ enter mark he hm f hf.stronglyMeasurable hi
  have hrow := (integrable_condExp : Integrable (μ[fun ω ↦ f (mark ω) |
    MeasurableSpace.comap enter inferInstance]) μ).congr hc
  unfold nativePriceMass
  rw [MarkedMass.ofLaw_accepted]
  change (∫ ω, f (mark ω) ∂μ)=_
  calc
    _ = ∫ ω, μ[fun ω ↦ f (mark ω) | MeasurableSpace.comap enter inferInstance] ω ∂μ :=
      (integral_condExp (Measurable.comap_le he)).symm
    _ = ∫ ω, priceRow r enter H o index s ok (enter ω) ∂μ := integral_congr_ae hc
    _ = _ := (integral_map he.aemeasurable
      (by
        exact (hf.stronglyMeasurable.integral_kernel
          (κ := nativePriceKernel r enter H o index s)).aestronglyMeasurable)).symm

end Law

/-- Component measurability does not discretize the cash ledger. -/
structure LedgerMeasurable {Ξ : Type*} [MeasurableSpace Ξ] (s : Ξ → Ledger N) : Prop where
  holders : ∀ i : Fin N, MeasurableSet {x | i.val ∈ (s x).holders}
  cash : ∀ i, Measurable (fun x ↦ (s x).cash i)

theorem legal_random_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) {s : Ξ → Ledger N}
    (hs : LedgerMeasurable s) (o : Ticket M) :
    MeasurableSet {x | o.Legal (h x) (s x)} := by
  by_cases hr : o.represented=true ∧ 0 ≤ o.price
  · simpa only [Ticket.Legal, hr.1, hr.2, true_and, Set.ofPred_and,
      compl_ofPred] using (hs.holders o.seller).inter
        ((hs.holders o.buyer).compl.inter
          ((measurableSet_le measurable_const (hs.cash o.buyer)).inter
            (o.marks_measurableSet hh)))
  · have he : {x | o.Legal (h x) (s x)}=∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hl
      exact hr ⟨hl.1,hl.2.1⟩
    rw [he]
    exact MeasurableSet.empty

/-- The first paid mark in a finite opportunity. Unsuccessful tickets do
not change the ledger; subsequent paid prices remain in `paidPrices`. -/
def firstPaidMark : List (Ticket M × Fin K) → Histories M → Ledger N → Option (Fin K)
  | [], _, _ => none
  | (o,k)::os, h, s => if o.Legal h s then some k else firstPaidMark os h s

theorem firstPaidMark_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) {s : Ξ → Ledger N}
    (hs : LedgerMeasurable s) (offers : List (Ticket M × Fin K)) :
    Measurable (fun x ↦ firstPaidMark offers (h x) (s x)) := by
  induction offers with
  | nil => exact measurable_const
  | cons o os ih =>
    exact Measurable.ite (legal_random_measurable hh hs o.1) measurable_const ih

theorem firstPaidMark_price (grid : Fin K → ℝ) (offers : List (Ticket M × Fin K))
    (hg : ∀ o ∈ offers, o.1.price=grid o.2) (h : Histories M) (s : Ledger N) :
    (firstPaidMark offers h s).map grid=
      (Ticket.paidPrices (offers.map Prod.fst) h s).head? := by
  induction offers with
  | nil => rfl
  | cons o os ih =>
    simp only [firstPaidMark, List.map_cons, Ticket.paidPrices]
    by_cases hl : o.1.Legal h s
    · simp [hl, hg o List.mem_cons_self]
    · have hz : o.1.settle h s=s := by simp [Ticket.settle,hl]
      simpa [hl,hz] using ih (fun o ho ↦ hg o (List.mem_cons_of_mem _ ho))

section Conditional
variable [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]

/-- This law is constructed from native histories, including random cash
and holdings. Its rows are disintegrated on the supplied FULL entering
state; no transition, acceptance probability or winner is postulated. -/
def firstPaidMass (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) : MarkedMass (Option (Fin K)) :=
  MarkedMass.ofLaw μ (fun ω ↦ firstPaidMark offers (nativeHistories r H ω) (s ω))
    (firstPaidMark_measurable (nativeHistories_measurable r H) hs offers)

def firstPaidKernel (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (enter : Ω → X) (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N) :
    Kernel X (Option (Fin K)) :=
  encounterKernel μ enter (fun ω ↦ firstPaidMark offers (nativeHistories r H ω) (s ω))

def paidRow (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (enter : Ω → X) (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (ok : Option (Fin K) → Bool) (x : X) : ℝ :=
  ∫ z, if ok z then (1:ℝ) else 0 ∂firstPaidKernel r enter H offers s x

theorem firstPaid_accepted_eq_row (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (enter : Ω → X) (he : Measurable enter) (H : ℝ≥0)
    (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N) (hs : LedgerMeasurable s)
    (ok : Option (Fin K) → Bool) :
    (firstPaidMass r H offers s hs).accepted ok=
      ∫ x, paidRow r enter H offers s ok x ∂μ.map enter := by
  let mark := fun ω ↦ firstPaidMark offers (nativeHistories r H ω) (s ω)
  have hm : Measurable mark :=
    firstPaidMark_measurable (nativeHistories_measurable r H) hs offers
  let f : Option (Fin K) → ℝ := fun z ↦ if ok z then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  have hi : Integrable (fun ω ↦ f (mark ω)) μ := Integrable.of_bound
    (hf.comp hm).aestronglyMeasurable 1 (.of_forall fun ω ↦ by dsimp [f]; split_ifs <;> norm_num)
  have hc := encounter_conditional_read μ enter mark he hm f hf.stronglyMeasurable hi
  unfold firstPaidMass
  rw [MarkedMass.ofLaw_accepted]
  change (∫ ω, f (mark ω) ∂μ)=_
  calc
    _ = ∫ ω, μ[fun ω ↦ f (mark ω) | MeasurableSpace.comap enter inferInstance] ω ∂μ :=
      (integral_condExp (Measurable.comap_le he)).symm
    _ = ∫ ω, paidRow r enter H offers s ok (enter ω) ∂μ := integral_congr_ae hc
    _ = _ := (integral_map he.aemeasurable
      (hf.stronglyMeasurable.integral_kernel
        (κ := firstPaidKernel r enter H offers s)).aestronglyMeasurable).symm

def paidMass (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) (k : Fin K) : ℝ := (firstPaidMass r H offers s hs).mass (some k)

theorem paidMass_nonneg (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) (k : Fin K) : 0 ≤ paidMass r H offers s hs k :=
  (firstPaidMass r H offers s hs).nonnegative _

theorem paidMass_eq_row (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (enter : Ω → X) (he : Measurable enter) (H : ℝ≥0)
    (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N) (hs : LedgerMeasurable s)
    (k : Fin K) : paidMass r H offers s hs k=
      ∫ x, paidRow r enter H offers s (fun z ↦ decide (z=some k)) x ∂μ.map enter := by
  simpa [MarkedMass.accepted, paidMass] using
      firstPaid_accepted_eq_row r enter he H offers s hs (fun z ↦ decide (z=some k))

theorem paidMass_total (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) :
    (∑ k, paidMass r H offers s hs k)=
      (firstPaidMass r H offers s hs).accepted Option.isSome := by
  simp [MarkedMass.accepted,Fintype.sum_option,paidMass]

end Conditional
end
end MindFormal.A617Market
