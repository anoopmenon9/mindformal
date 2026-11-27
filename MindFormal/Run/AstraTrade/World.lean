import MindFormal.Run.AstraTrade.Protocol
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A legal finite-population world program. Its finite calendar and taught
label meanings compute first assents and settlements from public records.
A consumer supplies bounded nonnegative sensory packets as a measurable
function of that ledger and the public history: this covers payments and
redemption, games, messages and subsequent group reads. No private bank or
analyst's rank enters the program. Strict-past evaluation is constructed. -/

namespace MindFormal.AstraTrade
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

private theorem first_slots {C : Type*} {h : FiniteActionHistory C} {lo hi : ℝ} {c : C} :
    First h lo hi c ↔ ∃ k, lo ≤ (h.val k).1 ∧ (h.val k).1 ≤ hi ∧
      (h.val k).2 = Sum.inl c ∧
      ∀ j < k, ∀ d, (h.val j).2 = Sum.inl d → (h.val j).1 < lo := by
  constructor
  · rintro ⟨k, t, hl, hu, he, hp⟩
    exact ⟨k, by simpa [he] using hl, by simpa [he] using hu, congrArg Prod.snd he, hp⟩
  · rintro ⟨k, hl, hu, he, hp⟩
    exact ⟨k, (h.val k).1, hl, hu, Prod.ext rfl he, hp⟩

theorem measurable_first {L : ℕ} (lo hi : ℝ) (c : Fin L) :
    MeasurableSet {h : FiniteActionHistory (Fin L) | First h lo hi c} := by
  have hm (k : ℕ) : Measurable (fun h : FiniteActionHistory (Fin L) ↦ h.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  simp only [first_slots, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply (measurableSet_le measurable_const (hm k).fst).inter
  apply (measurableSet_le (hm k).fst measurable_const).inter
  apply (measurableSet_eq_fun (hm k).snd measurable_const).inter
  have he : (fun h : FiniteActionHistory (Fin L) ↦
      ∀ j < k, ∀ d, (h.val j).2 = Sum.inl d → (h.val j).1 < lo) =
      (⋂ j, ⋂ (_ : j < k), ⋂ d : Fin L,
        {h : FiniteActionHistory (Fin L) | (h.val j).2 = Sum.inl d → (h.val j).1 < lo}) := by
    ext h
    change _ ↔ h ∈ ⋂ j, ⋂ (_ : j < k), ⋂ d : Fin L,
      {h : FiniteActionHistory (Fin L) | (h.val j).2 = Sum.inl d → (h.val j).1 < lo}
    simp only [mem_iInter, mem_ofPred_eq]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro d
  have hpred : MeasurableSet {h : FiniteActionHistory (Fin L) | (h.val j).2 ≠ Sum.inl d} :=
    (measurableSet_eq_fun (hm j).snd (measurable_const (a := Sum.inl d))).compl
  simpa only [imp_iff_not_or, ofPred_or] using hpred.union
    (measurableSet_lt (hm j).fst (measurable_const (a := lo)))

theorem measurable_accepts {L : ℕ} (lo hi : ℝ) (accept : Fin L → Prop) :
    MeasurableSet {h : FiniteActionHistory (Fin L) | Accepts h lo hi accept} := by
  simp only [Accepts, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun c ↦ (measurable_first lo hi c).inter (MeasurableSet.const _)

instance ledgerMeasurableSpace (N : ℕ) : MeasurableSpace (Ledger N) :=
  MeasurableSpace.comap (fun s ↦ (s.owners, s.cash)) inferInstance

theorem measurable_owners {N : ℕ} : Measurable (Ledger.owners (N := N)) :=
  measurable_fst.comp (comap_measurable (fun s : Ledger N ↦ (s.owners, s.cash)))

theorem measurable_cash {N : ℕ} : Measurable (Ledger.cash (N := N)) :=
  measurable_snd.comp (comap_measurable (fun s : Ledger N ↦ (s.owners, s.cash)))

theorem measurable_ledger {X : Type*} [MeasurableSpace X] {N : ℕ}
    {s : X → Ledger N} (ho : Measurable fun x ↦ (s x).owners)
    (hc : Measurable fun x ↦ (s x).cash) : Measurable s :=
  measurable_comap_iff.mpr (ho.prodMk hc)

theorem measurable_settlement {X : Type*} [MeasurableSpace X] {N : ℕ}
    (seller buyer : Fin N) (price : ℝ) (assents : X → Prop)
    (ha : MeasurableSet {x | assents x}) (s : X → Ledger N) (hs : Measurable s) :
    Measurable fun x ↦ (Ticket.mk seller buyer price (assents x)).settle (s x) := by
  have ho := measurable_owners.comp hs
  have hm := measurable_cash.comp hs
  have hx : MeasurableSet {x | (Ticket.mk seller buyer price (assents x)).Executes (s x)} := by
    unfold Ticket.Executes Ticket.Eligible
    have hseller : MeasurableSet {x | seller ∈ (s x).owners} :=
      (show MeasurableSet {z : Finset (Fin N) | seller ∈ z} from .of_discrete).preimage ho
    have hbuyer : MeasurableSet {x | buyer ∉ (s x).owners} :=
      (show MeasurableSet {z : Finset (Fin N) | buyer ∉ z} from .of_discrete).preimage ho
    have hfund := measurableSet_le (measurable_const (a := price))
      ((measurable_pi_apply buyer).comp hm)
    exact (hseller.inter (hbuyer.inter ((MeasurableSet.const (0 ≤ price)).inter hfund))).inter ha
  apply Measurable.ite hx _ hs
  apply measurable_ledger
  · exact (measurable_of_countable (fun h : Finset (Fin N) ↦ replaceOwner h seller buyer)).comp ho
  · apply Measurable.of_eval
    intro a
    exact (((measurable_pi_apply a).comp hm).add_const
      (if a = seller then price else 0)).sub_const (if a = buyer then price else 0)

variable {N P : ℕ} {C : Fin N → ℕ}
abbrev PublicHistory (C : Fin N → ℕ) := (a : Fin N) → FiniteActionHistory (Fin (C a))

namespace Protocol
variable (Q : Protocol (C := C) P)

def historyTicket (h : PublicHistory C) (o : Encounter N P) : Ticket N :=
  ⟨o.seller, o.buyer, Q.price o.price,
    Accepts (h o.seller) o.entry o.deadline (Q.accept o.seller false o.price) ∧
    Accepts (h o.buyer) o.entry o.deadline (Q.accept o.buyer true o.price)⟩

def historyLedger (os : List (Encounter N P)) (h : PublicHistory C) : Ledger N :=
  run (os.map (Q.historyTicket h)) Q.initial

theorem measurable_historyLedger (os : List (Encounter N P)) :
    Measurable (Q.historyLedger os) := by
  have aux : ∀ (os : List (Encounter N P)) (s : PublicHistory C → Ledger N), Measurable s →
      Measurable (fun h ↦ run (os.map (Q.historyTicket h)) (s h)) := by
    intro os
    induction os with
    | nil => exact fun _ hs ↦ hs
    | cons o os ih =>
      intro s hs
      apply ih
      apply measurable_settlement _ _ _ _ _ _ hs
      exact ((measurable_accepts o.entry o.deadline (Q.accept o.seller false o.price)).preimage
        (measurable_pi_apply o.seller)).inter
        ((measurable_accepts o.entry o.deadline (Q.accept o.buyer true o.price)).preimage
          (measurable_pi_apply o.buyer))
  exact aux os (fun _ ↦ Q.initial) measurable_const

/-- The delivery is explicit sensory data. Assigning a monetary balance
does not assign primary value to money or teach a bundle ranking. -/
structure Packets (sensed : (a : Fin N) → Finset (Fin (C a))) where
  deliver : Ledger N × PublicHistory C → GroupInput (Fin N) C
  measurable : Measurable deliver
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  bounds : ∀ z a i, 0 ≤ deliver z a i ∧ deliver z a i ≤ bound
  sensed : ∀ z a i, i ∉ sensed a → deliver z a i = 0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {sensed : (a : Fin N) → Finset (Fin (C a))}

def receiptWorld (os : List (Encounter N P)) (D : Packets sensed) :
    PrimitiveWorld μ ℱ sensed where
  emit := fun _ h _ ↦ D.deliver (Q.historyLedger os h, h)
  joint := by
    apply D.measurable.comp
    apply Measurable.prodMk
    · apply (Q.measurable_historyLedger os).comp
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    · apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    have hp : Measurable (fun p : Iic t × (ActionHistories (Fin N) C × Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val) := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact D.measurable.comp (((Q.measurable_historyLedger os).comp hp).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨D.bound, D.bound_nonnegative, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg D.bound_nonnegative).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg D.bound_nonnegative).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (D.bounds _ a i).1]
    exact (D.bounds _ a i).2⟩
  nonnegative := fun _ _ _ a i ↦ (D.bounds _ a i).1
  off_sensed := fun _ _ _ a i hi ↦ D.sensed _ a i hi

theorem historyLedger_conservation (os : List (Encounter N P)) (h : PublicHistory C) :
    (Q.historyLedger os h).owners.card = Q.initial.owners.card ∧
    (∑ a, (Q.historyLedger os h).cash a) = ∑ a, Q.initial.cash a ∧
    ∀ a, 0 ≤ (Q.historyLedger os h).cash a :=
  ⟨run_card _ _, run_cash _ _, run_funded _ _ Q.cash_nonnegative⟩

end Protocol
end
end MindFormal.AstraTrade
