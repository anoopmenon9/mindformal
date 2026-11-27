import MindFormal.Run.A617Market.Coupling
import MindFormal.Run.A595Trade.EnclosedRace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A full guard/score enclosure, including the first-event exclusion,
all output rivals and the actual residual release. No native mark is a field. -/
structure EnclosedSlot (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (index : ℕ) where
  winner : Fin (M a)
  L : ℝ
  U : ℝ
  eg : ℝ
  es : ℝ
  guard : ℝ → Fin (M a) → ℝ
  score : ℝ → Fin (M a) → ℝ
  window : L ≤ U
  released : r.nativeRelease H ω a false index ≤ U
  horizon : U ≤ H
  guard_error : ∀ t ∈ Icc (min (r.nativeRelease H ω a false index) L) U,∀ i,
    |r.nativeGuard H ω a false t i-guard t i| ≤ eg
  score_error : ∀ t ∈ Icc L U,∀ i,|r.nativeScore H ω a false t i-score t i| ≤ es
  before : ∀ t,r.nativeRelease H ω a false index ≤ t → t < L → ∀ i,guard t i < -eg
  qualifies : eg ≤ guard U winner
  rivals : ∀ t ∈ Icc L U,∀ i,i≠winner → -eg ≤ guard t i →
    eg ≤ guard t winner ∧ score t i+2*es < score t winner

namespace EnclosedSlot
variable {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
  {H : ℝ≥0} {ω : Ω} {a : Fin N} {index : ℕ}

theorem first (C : EnclosedSlot r H ω a index) (entry deadline : ℝ)
    (he : entry ≤ C.L) (hd : C.U ≤ deadline)
    (hp : ∀ j,j < index → ((r.records H ω a false).val.val j).2≠Sum.inr () →
      ((r.records H ω a false).val.val j).1 < entry) :
    FirstMark (nativeHistories r H ω) a index C.winner entry deadline :=
  (enclosed_first_margin r H ω a index C.winner entry deadline C.L C.U C.eg C.es
    C.guard C.score he C.window hd C.released C.horizon C.guard_error C.score_error
      C.before C.qualifies C.rivals hp).mark

theorem slot (C : EnclosedSlot r H ω a index) :
    ∃ t ∈ Icc C.L C.U,(r.records H ω a false).val.val index=(t,Sum.inl C.winner) := by
  apply ObservedContinuation.RaceMargin.native_mark (r := r)
    (L := C.L) (U := C.U) (w := C.winner)
  refine ⟨C.released,C.horizon,?_,?_,?_⟩
  · intro t ht hlt i
    have he := (abs_le.mp (C.guard_error t
      ⟨(min_le_left _ _).trans ht,hlt.le.trans C.window⟩ i)).2
    have hb := C.before t ht hlt i
    linarith
  · have he := (abs_le.mp (C.guard_error C.U
      ⟨(min_le_left _ _).trans C.released,le_rfl⟩ C.winner)).1
    linarith [C.qualifies]
  · intro t ht i hi hq
    have htime : t ∈ Icc (min (r.nativeRelease H ω a false index) C.L) C.U :=
      ⟨(min_le_right _ _).trans ht.1,ht.2⟩
    have he := (abs_le.mp (C.guard_error t htime i)).2
    have hd := C.rivals t ht i hi (by linarith)
    have hw := (abs_le.mp (C.guard_error t htime C.winner)).1
    have hsi := (abs_le.mp (C.score_error t ht i)).2
    have hsw := (abs_le.mp (C.score_error t ht C.winner)).1
    constructor <;> linarith

end EnclosedSlot

/-- Both acceptance and refusal cases are certified from complete path
inequalities. A wrong first output, a missed window, an earlier commitment,
and a wholly unqualified race are distinct failure cases. -/
inductive FirstDecision (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (index : ℕ) (label : Fin (M a))
    (entry deadline : ℝ) : Bool → Prop
  | yes (C : EnclosedSlot r H ω a index) (label_eq : C.winner=label)
      (entry_le : entry ≤ C.L) (deadline_ge : C.U ≤ deadline)
      (earlier : ∀ j,j < index → ((r.records H ω a false).val.val j).2≠Sum.inr () →
        ((r.records H ω a false).val.val j).1 < entry) :
      FirstDecision r H ω a index label entry deadline true
  | rival (C : EnclosedSlot r H ω a index) (different : C.winner≠label) :
      FirstDecision r H ω a index label entry deadline false
  | early (C : EnclosedSlot r H ω a index) (outside : C.U<entry) :
      FirstDecision r H ω a index label entry deadline false
  | late (C : EnclosedSlot r H ω a index) (outside : deadline<C.L) :
      FirstDecision r H ω a index label entry deadline false
  | prior (j : ℕ) (C : EnclosedSlot r H ω a j) (before_index : j < index)
      (not_before_entry : entry ≤ C.L) :
      FirstDecision r H ω a index label entry deadline false
  | defer (eg : ℝ) (guard : ℝ → Fin (M a) → ℝ)
      (error : ∀ t ∈ Icc (r.nativeRelease H ω a false index) H,∀ i,
        |r.nativeGuard H ω a false t i-guard t i| ≤ eg)
      (negative : ∀ t ∈ Icc (r.nativeRelease H ω a false index) H,∀ i,guard t i < -eg) :
      FirstDecision r H ω a index label entry deadline false

namespace FirstDecision
variable {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
  {H : ℝ≥0} {ω : Ω} {a : Fin N} {index : ℕ} {label : Fin (M a)}
  {entry deadline : ℝ} {bit : Bool}

theorem correct (C : FirstDecision r H ω a index label entry deadline bit) :
    FirstMark (nativeHistories r H ω) a index label entry deadline ↔ bit=true := by
  cases C with
  | yes C he hL hU hp => simpa only [he,iff_true] using C.first entry deadline hL hU hp
  | rival C hd =>
    obtain ⟨t,_,ht⟩ := C.slot
    simp only [Bool.false_eq_true,iff_false]
    intro h
    exact hd (Sum.inl.inj (by simpa only [nativeHistories,ht] using h.2.2.1))
  | early C he =>
    obtain ⟨t,ht,hs⟩ := C.slot
    simp only [Bool.false_eq_true,iff_false]
    intro h
    have hh : entry ≤ t := by simpa only [nativeHistories,hs] using h.1
    linarith [ht.2]
  | late C he =>
    obtain ⟨t,ht,hs⟩ := C.slot
    simp only [Bool.false_eq_true,iff_false]
    intro h
    have hh : t ≤ deadline := by simpa only [nativeHistories,hs] using h.2.1
    linarith [ht.1]
  | prior j C hj he =>
    obtain ⟨t,ht,hs⟩ := C.slot
    simp only [Bool.false_eq_true,iff_false]
    intro h
    have hh := h.2.2.2 j hj (by simp only [nativeHistories,hs]; simp)
    change ((r.records H ω a false).val.val j).1 < entry at hh
    rw [hs] at hh
    exact (not_lt_of_ge (he.trans ht.1)) hh
  | defer eg guard herr hneg =>
    have hd := r.native_defers H ω a false index (fun t ht i ↦ by
      have he := (abs_le.mp (herr t ht i)).2
      have hn := hneg t ht i
      linarith)
    simp only [Bool.false_eq_true,iff_false]
    intro h
    have hh := h.2.2.1
    simp [nativeHistories,hd,emptyActionSlot] at hh

end FirstDecision

/-- A finite native-reference certificate covers every required quote and
both assents, including refused and timed-out reference branches. -/
structure TicketDecision (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (reference : Histories M) (o : Ticket M) : Prop where
  quote : o.nativeQuote=true → FirstDecision r H ω o.quoter o.quoteIndex o.quoteLabel
    o.entry o.quoteDeadline (decide (FirstMark reference o.quoter o.quoteIndex o.quoteLabel
      o.entry o.quoteDeadline))
  seller : FirstDecision r H ω o.seller o.sellerIndex o.sellerLabel o.assentEntry o.deadline
    (decide (FirstMark reference o.seller o.sellerIndex o.sellerLabel o.assentEntry o.deadline))
  buyer : FirstDecision r H ω o.buyer o.buyerIndex o.buyerLabel o.assentEntry o.deadline
    (decide (FirstMark reference o.buyer o.buyerIndex o.buyerLabel o.assentEntry o.deadline))

theorem TicketDecision.marks {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {ω : Ω} {reference : Histories M} {o : Ticket M}
    (C : TicketDecision r H ω reference o) :
    o.Marks (nativeHistories r H ω) ↔ o.Marks reference := by
  have hs := C.seller.correct
  have hb := C.buyer.correct
  have hq := fun h ↦ (C.quote h).correct
  simp only [decide_eq_true_eq] at hs hb hq
  simp only [Ticket.Marks,hs,hb]
  exact and_congr (forall_congr' fun h ↦ hq h) Iff.rfl

namespace FinitePaid
variable {K : ℕ}

def flags : List (Ticket M × Fin K) → Histories M → Ledger N → List (Option (Fin K))
  | [],_,_ => []
  | (o,k)::os,h,s => (if o.Legal h s then some k else none)::flags os h (o.settle h s)

def vector (offers : List (Ticket M × Fin K)) (h : Histories M) (s : Ledger N) :
    Fin offers.length → Option (Fin K) := fun i ↦ (flags offers h s).getD i.val none

theorem read_measurable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {h : Ξ → Histories M} (hh : Measurable h) (offers : List (Ticket M × Fin K))
    (s : Ledger N) (f : List (Option (Fin K)) → E) :
    Measurable (fun x ↦ f (flags offers (h x) s)) := by
  induction offers generalizing s f with
  | nil => simpa only [flags] using (measurable_const (a := f []))
  | cons o os ih =>
    let settled : Ledger N := ⟨transfer s.holders o.1.seller.val o.1.buyer.val,by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_range.mpr o.1.buyer.isLt
      · exact s.within (Finset.mem_of_mem_erase hi),cashTransfer s.cash o.1.seller o.1.buyer o.1.price⟩
    have he : (fun x ↦ f (flags (o::os) (h x) s))=
        fun x ↦ if o.1.Legal (h x) s then f (some o.2::flags os (h x) settled)
          else f (none::flags os (h x) s) := by
      funext x
      simp only [flags,Ticket.settle]
      split_ifs <;> rfl
    rw [he]
    exact Measurable.ite (o.1.legal_measurableSet hh s)
      (ih settled (fun xs ↦ f (some o.2::xs))) (ih s (fun xs ↦ f (none::xs)))

theorem measurable_vector {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) (offers : List (Ticket M × Fin K)) (s : Ledger N) :
    Measurable (fun x ↦ vector offers (h x) s) :=
  read_measurable hh offers s (fun xs (i : Fin offers.length) ↦ xs.getD i.val none)

theorem flags_eq (offers : List (Ticket M × Fin K)) (h reference : Histories M)
    (hm : ∀ o ∈ offers,o.1.Marks h ↔ o.1.Marks reference) (s : Ledger N) :
    flags offers h s=flags offers reference s ∧
      Ticket.run (offers.map Prod.fst) h s=Ticket.run (offers.map Prod.fst) reference s := by
  induction offers generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    have hl : o.1.Legal h s ↔ o.1.Legal reference s := by
      simp only [Ticket.Legal,hm o List.mem_cons_self]
    have hz : o.1.settle h s=o.1.settle reference s := by
      unfold Ticket.settle
      simp only [hl]
    have ht := ih (fun u hu ↦ hm u (List.mem_cons_of_mem _ hu)) (o.1.settle reference s)
    simp only [flags,List.map_cons,Ticket.run,List.foldl_cons,hl,hz]
    exact ⟨congrArg (List.cons _) ht.1,ht.2⟩

end FinitePaid

/-- Complete finite price-mark vector TV. The error is for one common
path/stream/strip event and is paid once for the entire recursively settled
vector. All first decisions and the ensuing ledger agree by proved event
and ledger induction, rather than a supplied mark-equality premise. -/
theorem finite_native_vector_tv [IsProbabilityMeasure μ] {K : ℕ}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (offers : List (Ticket M × Fin K)) (s : Ledger N) (reference : Ω → Histories M)
    (href : Measurable reference) (good : Set Ω) (ε : ℝ)
    (cert : ∀ ω ∈ good,∀ o ∈ offers,TicketDecision r H ω (reference ω) o.1)
    (bad : μ.real goodᶜ ≤ ε) :
    tv (MarkedMass.ofLaw μ (fun ω ↦ FinitePaid.vector offers (nativeHistories r H ω) s)
      (FinitePaid.measurable_vector (nativeHistories_measurable r H) offers s)).mass
      (MarkedMass.ofLaw μ (fun ω ↦ FinitePaid.vector offers (reference ω) s)
        (FinitePaid.measurable_vector href offers s)).mass ≤ ε := by
  apply finite_mark_tv_enclosure _ _ _ _ good _ ε bad
  intro ω hω
  have he := (FinitePaid.flags_eq offers (nativeHistories r H ω) (reference ω)
    (fun o ho ↦ (cert ω hω o ho).marks) s).1
  exact funext fun i ↦ congrArg (fun xs ↦ xs.getD i.val none) he

end
end MindFormal.A617Market
