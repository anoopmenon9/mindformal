import MindFormal.Run.A595Trade.Ledger
import MindFormal.Run.GroupsWorld.PrimitiveWorld
set_option linter.style.header false

/-! F4's finite executable receipt program. The ledger inspects represented
contracts and first native marks, then sends a bounded sensory encoding of
its cash/inventory state. All evaluation is on strictly past group records.
The encoding is interface data; no ranking or private comparison is read. -/

namespace MindFormal.A595Trade
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N : ℕ} {M : Fin N → ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

theorem FirstMark.measurableSet {h : Ξ → Histories M} (hh : Measurable h)
    (a : Fin N) (index : ℕ) (label : Fin (M a)) (entry deadline : ℝ) :
    MeasurableSet {x | FirstMark (h x) a index label entry deadline} := by
  have hs (j : ℕ) : Measurable (fun x ↦ ((h x a).val j)) :=
    (measurable_pi_apply j).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply a).comp hh))
  unfold FirstMark
  refine (measurableSet_le measurable_const (hs index).fst).inter
    ((measurableSet_le (hs index).fst measurable_const).inter
      (((hs index).snd (measurableSet_singleton (Sum.inl label))).inter ?_))
  change MeasurableSet {x | ∀ j, j < index →
    ((h x a).val j).2 ≠ Sum.inr () → ((h x a).val j).1 < entry}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j < index
  · simp only [hj, true_implies]
    have ht := measurableSet_lt (hs j).fst (measurable_const (a := entry))
    have he := (hs j).snd (measurableSet_singleton (Sum.inr ()))
    convert he.union ht using 1
    ext x
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · simp [hj]

theorem Ticket.marks_measurableSet {h : Ξ → Histories M} (hh : Measurable h)
    (o : Ticket M) : MeasurableSet {x | o.Marks (h x)} := by
  have hq := FirstMark.measurableSet hh o.quoter o.quoteIndex o.quoteLabel
    o.entry o.quoteDeadline
  have hs := FirstMark.measurableSet hh o.seller o.sellerIndex o.sellerLabel
    o.assentEntry o.deadline
  have hb := FirstMark.measurableSet hh o.buyer o.buyerIndex o.buyerLabel
    o.assentEntry o.deadline
  by_cases hn : o.nativeQuote = true
  · by_cases hc : o.quoteDeadline < o.assentEntry
    · simpa [Ticket.Marks, hn, hc, Set.ofPred_and] using hq.inter (hs.inter hb)
    · simp [Ticket.Marks, hn, hc]
  · simpa [Ticket.Marks, hn, Set.ofPred_and] using hs.inter hb

theorem Ticket.legal_measurableSet {h : Ξ → Histories M} (hh : Measurable h)
    (o : Ticket M) (s : Ledger N) : MeasurableSet {x | o.Legal (h x) s} := by
  have hm := o.marks_measurableSet hh
  by_cases hc : o.represented = true ∧ 0 ≤ o.price ∧ o.seller.val ∈ s.holders ∧
      o.buyer.val ∉ s.holders ∧ o.price ≤ s.cash o.buyer
  · simpa [Ticket.Legal, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] using hm
  · have he : {x | o.Legal (h x) s} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hl
      exact hc ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.1⟩
    rw [he]
    exact MeasurableSet.empty

theorem Ticket.run_measurable {h : Ξ → Histories M} (hh : Measurable h)
    {E : Type*} [MeasurableSpace E] (f : Ledger N → E) (offers : List (Ticket M))
    (s : Ledger N) : Measurable (fun x ↦ f (Ticket.run offers (h x) s)) := by
  induction offers generalizing s with
  | nil => simpa only [run, List.foldl_nil] using
      (measurable_const : Measurable (fun _ : Ξ ↦ f s))
  | cons o os ih =>
    have he : (fun x ↦ f (Ticket.run (o::os) (h x) s)) =
        fun x ↦ if o.Legal (h x) s then
          f (Ticket.run os (h x) ⟨transfer s.holders o.seller.val o.buyer.val, by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact Finset.mem_range.mpr o.buyer.isLt
            · exact s.within (Finset.mem_of_mem_erase hi),
              cashTransfer s.cash o.seller o.buyer o.price⟩)
        else f (Ticket.run os (h x) s) := by
      funext x
      simp only [run, List.foldl_cons]
      unfold settle
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite (o.legal_measurableSet hh s) (ih _) (ih _)

def Ticket.runBound {E : Type*} [NormedAddCommGroup E] (f : Ledger N → E) :
    List (Ticket M) → Ledger N → ℝ
  | [], s => ‖f s‖
  | o::os, s => max (runBound f os s)
      (runBound f os ⟨transfer s.holders o.seller.val o.buyer.val, by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_range.mpr o.buyer.isLt
        · exact s.within (Finset.mem_of_mem_erase hi),
          cashTransfer s.cash o.seller o.buyer o.price⟩)

theorem Ticket.run_bound {E : Type*} [NormedAddCommGroup E] (f : Ledger N → E)
    (offers : List (Ticket M)) (s : Ledger N) (h : Histories M) :
    ‖f (Ticket.run offers h s)‖ ≤ Ticket.runBound f offers s := by
  induction offers generalizing s with
  | nil => exact le_rfl
  | cons o os ih =>
    unfold run
    change ‖f (run os h (o.settle h s))‖ ≤ _
    unfold settle
    split_ifs
    · exact (ih _).trans (le_max_right _ _)
    · exact (ih _).trans (le_max_left _ _)

end
end MindFormal.A595Trade
