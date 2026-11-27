import MindFormal.Tools.A617Market.AuctionBook
import MindFormal.Run.A617Market.FiniteCertificate
import MindFormal.Run.A595Trade.Construction

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N cap : ℕ} {M : Fin N → ℕ} {K : Type*}

abbrev Slot (N cap : ℕ) := Fin N × Fin cap
abbrev Code (M : Fin N → ℕ) (cap : ℕ) :=
  (Slot N cap → Slot N cap → Bool) × ((s : Slot N cap) → Fin (M s.1) ⊕ Unit)

def ordinal (s : Slot N cap) : ℕ := s.1.val*cap+s.2.val

/-- All action slots in a declared finite window are retained, including
off-turn, cancellation, invalid and no-action labels. Actual times order
the queue; the fixed ordinal breaks simultaneous arrival ties. -/
def encode (h : Histories M) : Code M cap :=
  (fun s t ↦ decide (((h s.1).val s.2.val).1 < ((h t.1).val t.2.val).1 ∨
    ((h s.1).val s.2.val).1=((h t.1).val t.2.val).1 ∧ ordinal s≤ordinal t),
    fun s ↦ ((h s.1).val s.2.val).2)

def decode (meaning : (a : Fin N) → Fin (M a) → Message K) (c : Code M cap) :
    List (Fin N × Message K) :=
  ((Finset.univ : Finset (Slot N cap)).toList.mergeSort (fun s t ↦ c.1 s t)).filterMap
    (fun s ↦ match c.2 s with
      | .inl i => some (s.1,meaning s.1 i)
      | .inr _ => none)

def snapshot (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K) (h : Histories M) :
    Book (Fin N) K × List (Option (Fill (Fin N) K)) :=
  run price initial (decode meaning (encode (cap:=cap) h))

theorem encode_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) :
    Measurable (fun x ↦ encode (cap:=cap) (h x)) := by
  have hs (s : Slot N cap) : Measurable (fun x ↦ (h x s.1).val s.2.val) :=
    (measurable_pi_apply s.2.val).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply s.1).comp hh))
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro s
    apply Measurable.of_eval
    intro t
    apply measurable_to_bool
    change MeasurableSet {x | decide (((h x s.1).val s.2.val).1<((h x t.1).val t.2.val).1 ∨
      ((h x s.1).val s.2.val).1=((h x t.1).val t.2.val).1 ∧ ordinal s≤ordinal t)=true}
    simp only [decide_eq_true_eq]
    by_cases ht : ordinal s≤ordinal t
    · simpa only [ht,and_true,Set.ofPred_or] using
        (measurableSet_lt (hs s).fst (hs t).fst).union
          (measurableSet_eq_fun (hs s).fst (hs t).fst)
    · simpa only [ht,and_false,or_false] using measurableSet_lt (hs s).fst (hs t).fst
  · exact Measurable.of_eval fun s ↦ (hs s).snd

theorem snapshot_read_measurable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {h : Ξ → Histories M} (hh : Measurable h) (price : K → ℝ)
    (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K) (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → E) :
    Measurable (fun x ↦ read (snapshot (cap:=cap) price meaning initial (h x))) :=
  (measurable_of_countable (fun c : Code M cap ↦ read (run price initial (decode meaning c)))).comp
    (encode_measurable hh)

def receiptBound (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → GroupInput (Fin N) M) : ℝ :=
  ∑ c : Code M cap,‖read (run price initial (decode meaning c))‖

theorem receipt_bound (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → GroupInput (Fin N) M)
    (h : Histories M) :
    ‖read (snapshot (cap:=cap) price meaning initial h)‖≤
      receiptBound (cap:=cap) price meaning initial read := by
  unfold snapshot receiptBound
  exact Finset.single_le_sum (f:=fun c : Code M cap ↦ ‖read (run price initial (decode meaning c))‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (encode h))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- The book emits only its actual public outcome. A finite experiment's
cap covers every potentially effective native slot; it is an enumeration
bound, never a supply of correct submissions. Sensory meanings and primary
profit/redemption packets are interface data and remain nonnegative. -/
def world (sensed : (a : Fin N) → Finset (Fin (M a)))
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → GroupInput (Fin N) M)
    (hn : ∀ s,0≤read s) (ho : ∀ s a i,i∉sensed a → read s a i=0) :
    PrimitiveWorld μ ℱ sensed where
  emit := fun _ h _ ↦ read (snapshot (cap:=cap) price meaning initial h)
  joint := by
    let past : ℝ≥0 × (ActionHistories (Fin N) M × Ω) → Histories M :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact snapshot_read_measurable hp price meaning initial read
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    let past : Iic H × (ActionHistories (Fin N) M × Ω) → Histories M :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact snapshot_read_measurable hp price meaning initial read
  common_bound := .of_forall fun _ _ _ ↦
    ⟨max 0 (receiptBound (cap:=cap) price meaning initial read),le_max_left _ _,
      fun _ _ ↦ (receipt_bound price meaning initial read _).trans (le_max_right _ _)⟩
  nonnegative := fun _ _ _ ↦ hn _
  off_sensed := fun _ _ _ a i hi ↦ ho _ a i hi

/-- Coefficient certificates determine the submitted labels. Order
preservation is separately retained because an earlier wrong book cannot
be treated as a small continuous-state error. -/
theorem native_snapshot {J : Type*} {n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0) (ω : Ω)
    (C : (s : Slot N cap) → EnclosedSlot r H ω s.1 s.2.val)
    (reference : Histories M)
    (labels : ∀ s,((reference s.1).val s.2.val).2=Sum.inl (C s).winner)
    (priority : ∀ s t,
      ((C s).U < (C t).L → ((reference s.1).val s.2.val).1<((reference t.1).val t.2.val).1) ∧
      (s≠t → ((C s).U < (C t).L ∨ (C t).U < (C s).L)))
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K) :
    snapshot (cap:=cap) price meaning initial (nativeHistories r H ω)=
      snapshot (cap:=cap) price meaning initial reference := by
  have he : encode (cap:=cap) (nativeHistories r H ω)=encode (cap:=cap) reference := by
    apply Prod.ext
    · funext s t
      obtain ⟨us,hus,hes⟩ := (C s).slot
      obtain ⟨ut,hut,het⟩ := (C t).slot
      by_cases hst : s=t
      · subst t
        simp [encode]
      · rcases (priority s t).2 hst with hlt | hgt
        · have ha : us<ut := lt_of_le_of_lt hus.2 (hlt.trans_le hut.1)
          have hr := (priority s t).1 hlt
          simp only [encode,nativeHistories,hes,het,ha,hr,
            ne_of_lt ha,ne_of_lt hr,true_or,decide_true]
        · have ha : ut<us := lt_of_le_of_lt hut.2 (hgt.trans_le hus.1)
          have hr := (priority t s).1 hgt
          simp only [encode,nativeHistories,hes,het,not_lt_of_ge ha.le,
            not_lt_of_ge hr.le,ne_of_gt ha,ne_of_gt hr,false_and,false_or,decide_false]
    · funext s
      obtain ⟨t,_,ht⟩ := (C s).slot
      simpa only [encode,nativeHistories,ht] using (labels s).symm
  exact congrArg (fun c ↦ run price initial (decode meaning c)) he

end
end MindFormal.A617Market.Auction
