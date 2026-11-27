import MindFormal.Chapters.Ch16.MarketReplay
import Mathlib.Logic.Equiv.Option
import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.MarketReplay
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- The first-act option carries precisely the sigma algebra transported
from a timed label or a separate absent marker. -/
@[instance_reducible] def firstSpace {C : Type*} [MeasurableSpace C] :
    MeasurableSpace (Option (ℝ≥0 × C)) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} (ℝ≥0 × C)) inferInstance

attribute [local instance] firstSpace

/-- The specified first-act encoding is a measurable equivalence. -/
def firstEquiv {C : Type*} [MeasurableSpace C] :
    Option (ℝ≥0 × C) ≃ᵐ (ℝ≥0 × C) ⊕ PUnit where
  toEquiv := Equiv.optionEquivSumPUnit _
  measurable_toFun := comap_measurable _
  measurable_invFun := measurable_comap_iff.mpr (by simpa using (measurable_id :
    Measurable (id : (ℝ≥0 × C) ⊕ PUnit → (ℝ≥0 × C) ⊕ PUnit)))

/-- The absent first act has a dummy zero time; its separate label
retains absence, so this does not replace a missing act by an act at zero. -/
def firstTime {C : Type*} (q : Option (ℝ≥0 × C)) : ℝ≥0 := q.elim 0 Prod.fst

/-- The finite first-act label retains the absent marker. -/
def firstLabel {C : Type*} (q : Option (ℝ≥0 × C)) : Option C := q.map Prod.snd

/-- The first-act time read is measurable in the transported structure. -/
theorem firstTime_measurable {C : Type*} [MeasurableSpace C] :
    Measurable (firstTime (C := C)) := by
  convert (measurable_fst.sumElim measurable_const).comp
    (firstEquiv (C := C)).measurable using 1
  · funext q
    cases q <;> rfl

local instance finiteOptionSpace (C : Type*) [Countable C] : MeasurableSpace (Option C) := ⊤
local instance finiteOptionSingleton (C : Type*) [Countable C] :
    MeasurableSingletonClass (Option C) := ⟨fun _ ↦ trivial⟩

/-- The first-act label read is measurable; labels are finite and discrete. -/
theorem firstLabel_measurable {C : Type*} [MeasurableSpace C] [Countable C]
    [MeasurableSingletonClass C] : Measurable (firstLabel (C := C)) := by
  convert (((measurable_of_countable (some : C → Option C)).comp measurable_snd).sumElim
    measurable_const).comp (firstEquiv (C := C)).measurable using 1
  · funext q
    cases q <;> rfl

/-- Building a timed present act is measurable. -/
theorem firstSome_measurable {C : Type*} [MeasurableSpace C] :
    Measurable (some : ℝ≥0 × C → Option (ℝ≥0 × C)) := by
  apply measurable_comap_iff.mpr
  exact measurable_inl

/-- Reconstruction from time and finite optional label is measurable. -/
theorem firstFrom_measurable {C : Type*} [MeasurableSpace C] [Countable C] :
    Measurable (fun p : ℝ≥0 × Option C ↦ p.2.map (fun i ↦ (p.1, i))) := by
  apply measurable_from_prod_countable_left
  intro label
  cases label with
  | none => exact measurable_const
  | some i => exact firstSome_measurable.comp (measurable_id.prodMk measurable_const)

/-- Translating first-act times is measurable and preserves absence. -/
theorem firstMap_measurable {C : Type*} [MeasurableSpace C] [Countable C]
    [MeasurableSingletonClass C] :
    Measurable (fun p : ℝ≥0 × Option (ℝ≥0 × C) ↦ p.2.map (fun q ↦ (p.1 + q.1, q.2))) := by
  convert firstFrom_measurable.comp
    ((measurable_fst.add (firstTime_measurable.comp measurable_snd)).prodMk
      (firstLabel_measurable.comp measurable_snd)) using 1
  · funext p
    rcases p with ⟨t, q⟩
    cases q <;> rfl
  all_goals infer_instance

/-- The first slot is a measurable timed label or absence. -/
theorem firstSlot_measurable {n : ℕ} : Measurable (firstSlot (C := Fin n)) := by
  have hf : Measurable (fun p : ℝ × (Fin n ⊕ Unit) ↦
      match p.2 with
      | .inl i => some (p.1.toNNReal, i)
      | .inr _ => none) := by
    apply measurable_from_prod_countable_left
    intro label
    cases label with
    | inl i =>
      exact firstSome_measurable.comp (measurable_id.real_toNNReal.prodMk measurable_const)
    | inr u => exact measurable_const
  have hx : Measurable (fun h : FiniteActionHistory (Fin n) ↦ h.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  convert hf.comp hx using 1
  funext h
  cases hs : (h.val 0).2 <;> simp [firstSlot, hs]

/-- Closed restriction is jointly measurable for finite timed records. -/
theorem closedHistory_measurable {n : ℕ} :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin n) ↦ closedHistory p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have hk : Measurable (fun p : ℝ × FiniteActionHistory (Fin n) ↦ p.2.val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)
  exact hk.ite (measurableSet_le hk.fst measurable_fst) measurable_const

/-- Translating an occupied slot and keeping the empty marker is measurable. -/
theorem shiftActionSlot_measurable {n : ℕ} :
    Measurable (fun p : ℝ × ActionSlot (Fin n) ↦ shiftActionSlot p.1 p.2) := by
  have hf : Measurable (fun p : (ℝ × ℝ) × (Fin n ⊕ Unit) ↦
      match p.2 with
      | .inl i => (p.1.1 + p.1.2, Sum.inl i)
      | .inr _ => emptyActionSlot (Fin n)) := by
    apply measurable_from_prod_countable_left
    intro label
    cases label with
    | inl i => exact (measurable_fst.add measurable_snd).prodMk measurable_const
    | inr u => exact measurable_const
  have hx : Measurable (fun p : ℝ × ActionSlot (Fin n) ↦ ((p.1, p.2.1), p.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  convert hf.comp hx using 1
  funext p
  cases hs : p.2.2 <;> simp [shiftActionSlot, hs]

/-- The rebased rest is jointly measurable, including its variable
starting slot determined by the closed prefix. -/
theorem laterHistory_measurable {n : ℕ} :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin n) ↦ laterHistory p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  exact shiftActionSlot_measurable.comp (measurable_fst.neg.prodMk
    (history_slot_measurable.comp (measurable_snd.prodMk
      ((nextIndex_measurable.comp closedHistory_measurable).add_const k))))

/-- First-act collection is jointly measurable in age, stored act and
record; it retains a present old act and otherwise translates the first slot. -/
theorem collect_measurable {n : ℕ} : Measurable (fun p :
    (ℝ≥0 × Option (ℝ≥0 × Fin n)) × FiniteActionHistory (Fin n) ↦
      collect p.1.1 p.1.2 p.2) := by
  have hnone : MeasurableSet {p : (ℝ≥0 × Option (ℝ≥0 × Fin n)) ×
      FiniteActionHistory (Fin n) | firstLabel p.1.2 = none} :=
    measurableSet_eq_fun (firstLabel_measurable.comp measurable_fst.snd) measurable_const
  have hm : Measurable (fun p : (ℝ≥0 × Option (ℝ≥0 × Fin n)) ×
      FiniteActionHistory (Fin n) ↦ (firstSlot p.2).map (fun q ↦ (p.1.1 + q.1, q.2))) :=
    firstMap_measurable.comp
      (measurable_fst.fst.prodMk (firstSlot_measurable.comp measurable_snd))
  convert hm.ite hnone measurable_fst.snd using 1
  · funext p
    rcases p with ⟨⟨t, q⟩, h⟩
    cases q <;> simp [collect, firstLabel]
  all_goals infer_instance

/-- A party's capped elapsed end is jointly measurable. -/
theorem partyEnd_measurable {n : ℕ} : Measurable (fun p :
    (ℝ≥0 × Option (ℝ≥0 × Fin n)) × FiniteActionHistory (Fin n) ↦
      partyEnd p.1.1 p.1.2 p.2) := by
  have ho : MeasurableSet {p : (ℝ≥0 × Option (ℝ≥0 × Fin n)) ×
      FiniteActionHistory (Fin n) | firstLabel p.1.2 = none} :=
    measurableSet_eq_fun (firstLabel_measurable.comp measurable_fst.snd) measurable_const
  have hn : MeasurableSet {p : (ℝ≥0 × Option (ℝ≥0 × Fin n)) ×
      FiniteActionHistory (Fin n) | firstLabel (firstSlot p.2) = none} :=
    measurableSet_eq_fun (firstLabel_measurable.comp
      (firstSlot_measurable.comp measurable_snd)) measurable_const
  have htime : Measurable (fun p : (ℝ≥0 × Option (ℝ≥0 × Fin n)) ×
      FiniteActionHistory (Fin n) ↦ min (firstTime (firstSlot p.2)) p.1.1) :=
    (firstTime_measurable.comp (firstSlot_measurable.comp measurable_snd)).min measurable_fst.fst
  convert (measurable_fst.fst.ite hn htime).ite ho (measurable_const (a := (0 : ℝ≥0))) using 1
  · funext p
    rcases p with ⟨⟨t, q⟩, h⟩
    simp only [partyEnd]
    cases q <;> cases firstSlot h <;> simp [firstLabel, firstTime]
  all_goals infer_instance

variable {A Price : Type*} {N : A → ℕ}
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Finite Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]

/-- The offered-pair read keeps idle phases distinct. -/
def planOffer : Plan A Price → Option (Bilateral.Offer A Price)
  | .inl offer => some offer
  | .inr _ => none

/-- Finite offer selection from a phase plan is measurable. -/
theorem planOffer_measurable : Measurable (planOffer (A := A) (Price := Price)) :=
  (measurable_of_countable _).sumElim measurable_const

omit [Finite A] [MeasurableSingletonClass A] [Finite Price] [MeasurableSingletonClass Price] in
/-- The primitive plan's length is a measurable read. -/
theorem length_measurable (deadline : ℝ≥0) : Measurable (length (A := A) (Price := Price)
  deadline) :=
  measurable_const.sumElim measurable_id

omit [Finite A] [MeasurableSingletonClass A] [Finite Price] [MeasurableSingletonClass Price] in
/-- The fresh-phase constructor is measurable. -/
theorem fresh_measurable : Measurable (fresh (A := A) (N := N) (Price := Price)) :=
  measurable_id.prodMk (measurable_const.prodMk measurable_const)

/-- Phase observation is jointly measurable in the phase, elapsed
time and prescribed finite records. -/
theorem observe_measurable : Measurable (fun p : (Phase A N Price × ℝ≥0) ×
    ((a : A) → FiniteActionHistory (Fin (N a))) ↦ observe p.1.1 p.1.2 p.2) := by
  apply Measurable.prodMk measurable_fst.fst.fst
  apply Measurable.prodMk (measurable_fst.fst.snd.fst.add measurable_fst.snd)
  apply Measurable.of_eval
  intro a
  have hf : Measurable (fun p : ((Phase A N Price × ℝ≥0) ×
      ((a : A) → FiniteActionHistory (Fin (N a)))) × Option (Bilateral.Offer A Price) ↦
      match p.2 with
      | none => none
      | some offer => if a = offer.1 ∨ a = offer.2.1 then
          collect p.1.1.1.2.1 (p.1.1.1.2.2 a) (p.1.2 a) else none) := by
    apply measurable_from_prod_countable_left
    intro offer
    cases offer with
    | none => exact measurable_const
    | some offer =>
      by_cases ha : a = offer.1 ∨ a = offer.2.1
      · simp only [ha, ite_true]
        have hx' : Measurable (fun p : (Phase A N Price × ℝ≥0) ×
            ((a : A) → FiniteActionHistory (Fin (N a))) ↦
            ((p.1.1.2.1, p.1.1.2.2 a), p.2 a)) :=
          ((measurable_fst.fst.snd.fst.prodMk
          ((measurable_pi_apply a).comp measurable_fst.fst.snd.snd)).prodMk
          ((measurable_pi_apply a).comp measurable_snd))
        exact (collect_measurable (n := N a)).comp hx'
      · simpa only [ha, ite_false] using (measurable_const (a := (none : Option (ℝ≥0 × Fin (N a)))))
  have hx : Measurable (fun p : (Phase A N Price × ℝ≥0) ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦ (p, planOffer p.1.1.1)) :=
    measurable_id.prodMk (planOffer_measurable.comp measurable_fst.fst.fst)
  convert hf.comp hx using 1
  funext p
  cases hp : p.1.1.1 <;> simp [planOffer, hp]

/-- The phase-end duration is jointly measurable in the ordinary phase
coordinates and prescribed records. -/
theorem phaseEnd_measurable (deadline : ℝ≥0) : Measurable (fun p : Phase A N Price ×
    ((a : A) → FiniteActionHistory (Fin (N a))) ↦ phaseEnd deadline p.1 p.2) := by
  have hr : Measurable (fun p : Phase A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦ length deadline p.1.1 - p.1.2.1) :=
    (length_measurable deadline |>.comp measurable_fst.fst).sub measurable_fst.snd.fst
  have hp a : Measurable (fun p : Phase A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦
        partyEnd (length deadline p.1.1 - p.1.2.1) (p.1.2.2 a) (p.2 a)) :=
    partyEnd_measurable.comp ((hr.prodMk
      ((measurable_pi_apply a).comp measurable_fst.snd.snd)).prodMk
        ((measurable_pi_apply a).comp measurable_snd))
  have hf : Measurable (fun p : (Phase A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a)))) × Option (Bilateral.Offer A Price) ↦
      match p.2 with
      | none => length deadline p.1.1.1 - p.1.1.2.1
      | some offer => max
          (partyEnd (length deadline p.1.1.1 - p.1.1.2.1) (p.1.1.2.2 offer.1) (p.1.2 offer.1))
          (partyEnd (length deadline p.1.1.1 - p.1.1.2.1)
            (p.1.1.2.2 offer.2.1) (p.1.2 offer.2.1))) := by
    apply measurable_from_prod_countable_left
    intro offer
    cases offer with
    | none => exact hr
    | some offer => exact (hp offer.1).max (hp offer.2.1)
  have hx : Measurable (fun p : Phase A N Price ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦ (p, planOffer p.1.1)) :=
    measurable_id.prodMk (planOffer_measurable.comp measurable_fst.fst)
  convert hf.comp hx using 1
  funext p
  cases hs : p.1.1 <;> simp [phaseEnd, planOffer, hs]

variable [DecidableEq A]

omit [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A] in
/-- The existing ledger's first-acceptance read on a stored first act
is exactly its finite taught label read. -/
theorem firstAccepts_firstHistory (a : A) (accept : Fin (N a) → Bool)
    (q : Option (ℝ≥0 × Fin (N a))) :
    Bilateral.firstAccepts accept (firstHistory q) = (firstLabel q).elim false accept := by
  cases q <;> simp [Bilateral.firstAccepts, firstHistory, firstLabel, emptyHistory, emptyActionSlot]

omit [Finite Price] [MeasurableSingletonClass Price] in
omit [Finite A] [MeasurableSingletonClass A] in
/-- At a fixed offer, the physical transfer computed from stored first
acts is jointly measurable in the ledger and phase coordinates. -/
theorem settle_offer_measurable (price : Price → ℝ)
    (accept : (a : A) → Fin (N a) → Bool) (offer : Bilateral.Offer A Price) :
    Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦
      Bilateral.settle price offer p.1 accept (fun a ↦ firstHistory (p.2.2.2 a))) := by
  have hact a : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦
      Bilateral.firstAccepts (accept a) (firstHistory (p.2.2.2 a))) := by
    simp only [firstAccepts_firstHistory]
    have hslot : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦ p.2.2.2 a) :=
      (measurable_pi_apply a).comp measurable_snd.snd.snd
    exact (measurable_of_countable (fun q : Option (Fin (N a)) ↦ q.elim false (accept a))).comp
      ((firstLabel_measurable (C := Fin (N a))).comp hslot)
  have htest : MeasurableSet {p : Bilateral.Ledger A × Phase A N Price |
      Bilateral.Executes price offer p.1 accept (fun a ↦ firstHistory (p.2.2.2 a))} :=
    (measurableSet_eq_fun (hact offer.1) measurable_const).inter
      ((measurableSet_eq_fun (hact offer.2.1) measurable_const).inter
        ((measurableSet_le measurable_const
          ((measurable_pi_apply offer.1).comp measurable_fst.fst)).inter
          (measurableSet_le measurable_const
            ((measurable_pi_apply offer.2.1).comp measurable_fst.snd))))
  have hu : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦
      Function.update (Function.update p.1.1 offer.1 (p.1.1 offer.1 - 1))
        offer.2.1 (p.1.1 offer.2.1 + 1)) := by
    apply Measurable.of_eval
    intro a
    have hu' b : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦ p.1.1 b) :=
      (measurable_pi_apply b).comp measurable_fst.fst
    by_cases hb : a = offer.2.1
    · subst a
      simpa only [Function.update_self] using (hu' offer.2.1).add_const 1
    · by_cases hs : a = offer.1
      · subst a
        simpa only [Function.update_of_ne hb, Function.update_self] using
          (hu' offer.1).sub_const 1
      · simpa only [Function.update_of_ne hb, Function.update_of_ne hs] using
          hu' a
  have hm : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦
      Function.update (Function.update p.1.2 offer.1 (p.1.2 offer.1 + price offer.2.2))
        offer.2.1 (p.1.2 offer.2.1 - price offer.2.2)) := by
    apply Measurable.of_eval
    intro a
    have hm' b : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦ p.1.2 b) :=
      (measurable_pi_apply b).comp measurable_fst.snd
    by_cases hb : a = offer.2.1
    · subst a
      simpa only [Function.update_self] using (hm' offer.2.1).sub_const (price offer.2.2)
    · by_cases hs : a = offer.1
      · subst a
        simpa only [Function.update_of_ne hb, Function.update_self] using
          (hm' offer.1).add_const (price offer.2.2)
      · simpa only [Function.update_of_ne hb, Function.update_of_ne hs] using
          hm' a
  exact (hu.prodMk hm).ite htest measurable_fst

/-- Market settlement, including idle phases, is jointly measurable. -/
theorem settle_measurable (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool) :
    Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦ settle price accept p.1 p.2) := by
  have hf : Measurable (fun p : (Bilateral.Ledger A × Phase A N Price) ×
      Option (Bilateral.Offer A Price) ↦ match p.2 with
      | none => p.1.1
      | some offer => Bilateral.settle price offer p.1.1 accept
          (fun a ↦ firstHistory (p.1.2.2.2 a))) := by
    apply measurable_from_prod_countable_left
    intro offer
    cases offer with
    | none => exact measurable_fst
    | some offer => exact settle_offer_measurable price accept offer
  have hx : Measurable (fun p : Bilateral.Ledger A × Phase A N Price ↦
      (p, planOffer p.2.1)) := measurable_id.prodMk
    (planOffer_measurable.comp measurable_snd.fst)
  convert hf.comp hx using 1
  funext p
  cases hs : p.2.1 <;> simp [settle, planOffer, hs]

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty A]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

omit [Nonempty A] in
/-- Each finite replay level is measurable on prescribed chronological
records. This uses the stream's existing joint law and the primitive jump. -/
theorem replayFuel_measurable (stream : HomogeneousGroupWorld I G) (deadline : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price)
    (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦
      jump p.1 p.2.1 p.2.2)) (fuel : ℕ)
    {X : Type*} [MeasurableSpace X]
    (m : X → Memory stream.world.Memory A N Price)
    (w : X → J ⊕ stream.world.Private → C(ℝ≥0, ℝ))
    (t : X → ℝ≥0) (h : X → FiniteClocks.Histories A N)
    (hm : Measurable m) (hw : Measurable w) (ht : Measurable t) (hh : Measurable h) :
    Measurable (fun x ↦ replayFuel stream deadline price accept jump fuel
      (m x) (w x) (t x) (fun a ↦ (h x a).val)) := by
  induction fuel generalizing m w t h with
  | zero => exact hm
  | succ fuel ih =>
    have hraw : Measurable (fun x a ↦ (h x a).val) :=
      Measurable.of_eval fun a ↦ measurable_subtype_coe.comp ((measurable_pi_apply a).comp hh)
    let e := fun x ↦ phaseEnd deadline (m x).2.2 (fun a ↦ (h x a).val)
    have he : Measurable e := (phaseEnd_measurable deadline).comp (hm.snd.snd.prodMk hraw)
    let closed := fun (s : X → ℝ≥0) x a ↦
      (⟨closedHistory (s x) (h x a).val,
        closedHistory_chronological (h x a).property (s x)⟩ :
        {r : FiniteActionHistory (Fin (N a)) // ChronologicalHistory r})
    have hc s (hs : Measurable s) : Measurable (closed s) := by
      apply Measurable.of_eval
      intro a
      exact (closedHistory_measurable.comp
        ((measurable_coe_nnreal_real.comp hs).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp hh)))).subtype_mk
    have hcr s (hs : Measurable s) : Measurable (fun x a ↦ (closed s x a).val) :=
      Measurable.of_eval fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply a).comp (hc s hs))
    have ha s (hs : Measurable s) : Measurable (fun x ↦
        stream.advance (m x).1 (w x) (s x) (fun a ↦ (closed s x a).val)) :=
      stream.advance_joint.comp (((hm.fst.prodMk hw).prodMk (hc s hs)).prodMk hs)
    have ho s (hs : Measurable s) : Measurable (fun x ↦
        observe (m x).2.2 (s x) (fun a ↦ (closed s x a).val)) :=
      observe_measurable.comp ((hm.snd.snd.prodMk hs).prodMk (hcr s hs))
    let ep := fun x ↦ observe (m x).2.2 (e x) (fun a ↦ (closed e x a).val)
    have hep : Measurable ep := ho e he
    let next := fun x ↦ jump
      (stream.advance (m x).1 (w x) (e x) (fun a ↦ (closed e x a).val))
      (settle price accept (m x).2.1 (ep x)) (ep x)
    have hn : Measurable next := hjump.comp ((ha e he).prodMk
      (((settle_measurable price accept).comp (hm.snd.fst.prodMk hep)).prodMk hep))
    let rest := fun x a ↦
      (⟨laterHistory (e x) (h x a).val,
        (closed_later_cutValid (h x a).property (e x)).2.2.1⟩ :
        {r : FiniteActionHistory (Fin (N a)) // ChronologicalHistory r})
    have hr : Measurable rest := by
      apply Measurable.of_eval
      intro a
      exact (laterHistory_measurable.comp
        ((measurable_coe_nnreal_real.comp he).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp hh)))).subtype_mk
    have hshift : Measurable (fun x j ↦ SourceReplay.shifted (e x) (w x j)) :=
      Measurable.of_eval fun j ↦ SourceReplay.measurable_shifted.comp
        (he.prodMk ((measurable_pi_apply j).comp hw))
    have hrec := ih (fun x ↦ ((next x).1, (next x).2.1, fresh (next x).2.2))
      (fun x j ↦ SourceReplay.shifted (e x) (w x j)) (fun x ↦ t x - e x) rest
      (hn.fst.prodMk (hn.snd.fst.prodMk (fresh_measurable.comp hn.snd.snd)))
      hshift (ht.sub he) hr
    exact ((ha t ht).prodMk (hm.snd.fst.prodMk (ho t ht))).ite
      (measurableSet_lt ht he) hrec

variable [Fintype A]

omit [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq A]
  [Nonempty A] in
/-- The explicit adequate replay budget is a measurable natural count. -/
theorem budget_measurable (deadline minimum : ℝ≥0) : Measurable (fun p :
    ((a : A) → FiniteActionHistory (Fin (N a))) × ℝ≥0 ↦ budget deadline minimum p.2 p.1) := by
  have hs : Measurable (fun p : ((a : A) → FiniteActionHistory (Fin (N a))) × ℝ≥0 ↦
      ∑ a, nextIndex (p.1 a)) :=
    Finset.measurable_sum _ (fun a _ ↦ nextIndex_measurable.comp
      ((measurable_pi_apply a).comp measurable_fst))
  exact ((hs.add (((measurable_coe_nnreal_real.comp measurable_snd).div_const
    (min (deadline : ℝ) minimum)).nat_ceil)).const_mul 2).add_const 3

attribute [local irreducible] replayFuel budget nextIndex

omit [Finite A] [Nonempty A] in
/-- Joint measurability of the actual replay, with its computed fuel,
on exactly the chronological record domain of the homogeneous class. -/
theorem replay_measurable (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
    (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
    (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
      stream.world.Memory × Bilateral.Ledger A × Plan A Price)
    (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦
      jump p.1 p.2.1 p.2.2)) : Measurable (fun p :
      ((Memory stream.world.Memory A N Price × (J ⊕ stream.world.Private → C(ℝ≥0, ℝ))) ×
        FiniteClocks.Histories A N) × ℝ≥0 ↦
      replay stream deadline minimum price accept jump p.1.1.1 p.1.1.2 p.2
        (fun a ↦ (p.1.2 a).val)) := by
  unfold replay
  let X := ((Memory stream.world.Memory A N Price ×
    (J ⊕ stream.world.Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0
  have hf : Measurable (fun p : X × ℕ ↦
      replayFuel stream deadline price accept jump p.2 p.1.1.1.1 p.1.1.1.2 p.1.2
        (fun a ↦ (p.1.1.2 a).val)) := by
    apply measurable_from_prod_countable_left
    intro fuel
    exact replayFuel_measurable stream deadline price accept jump hjump fuel
      (fun p : X ↦ p.1.1.1) (fun p : X ↦ p.1.1.2) (fun p : X ↦ p.2)
      (fun p : X ↦ p.1.2) measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_snd measurable_fst.snd
  have hraw : Measurable (fun p : X ↦ fun a ↦ (p.1.2 a).val) :=
    Measurable.of_eval fun a ↦ measurable_subtype_coe.comp
      ((measurable_pi_apply a).comp measurable_fst.snd)
  have hb : Measurable (fun p : X ↦ budget deadline minimum p.2
      (fun a ↦ (p.1.2 a).val)) :=
    (budget_measurable (A := A) (N := N) deadline minimum).comp
      (hraw.prodMk measurable_snd)
  exact hf.comp (measurable_id.prodMk hb)

end
end MindFormal.MarketReplay
