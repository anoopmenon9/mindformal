import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A one-good interface settles only the declared, represented, funded
pair of actual assent marks. Invalid or absent marks remain in the records.
The finite list can depend on the entire realized protocol branch. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

structure GoodHolding where
  owner : Bool
  cash : Bool → ℝ

structure TradeTicket (N : Bool → ℕ) where
  seller : Bool
  price : ℝ
  time : ℝ≥0
  represented : Bool
  index : Bool → ℕ
  label : (a : Bool) → Fin (N a)

namespace TradeTicket
variable {Ω J : Type*} [MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  (r : ObservedContinuation μ ℱ Bool N n V Λ J) (H : ℝ≥0) (ω : Ω)

def Assents (o : TradeTicket N) : Prop :=
  ∀ a, ∃ t : ℝ, 0 ≤ t ∧ t ≤ o.time ∧
    (r.records H ω a false).val.val (o.index a) = (t, Sum.inl (o.label a))

def Legal (o : TradeTicket N) (s : GoodHolding) : Prop :=
  o.represented = true ∧ 0 ≤ o.price ∧ s.owner = o.seller ∧
    o.price ≤ s.cash (!o.seller) ∧ o.Assents r H ω

def settle (o : TradeTicket N) (s : GoodHolding) : GoodHolding :=
  if o.Legal r H ω s then
    ⟨!o.seller, fun a ↦ if a = o.seller then s.cash a + o.price else s.cash a - o.price⟩
  else s

theorem settle_feasible (o : TradeTicket N) (s : GoodHolding)
    (hs : ∀ a, 0 ≤ s.cash a) : ∀ a, 0 ≤ (o.settle r H ω s).cash a := by
  intro a
  unfold settle
  split_ifs with h
  · by_cases ha : a = o.seller
    · simp only [ha, ite_true]
      exact add_nonneg (hs _) h.2.1
    · simp only [ha, ite_false]
      have he : a = !o.seller := by cases he : o.seller <;> cases a <;> simp_all
      exact sub_nonneg.mpr (he ▸ h.2.2.2.1)
  · exact hs a

theorem settle_cash_sum (o : TradeTicket N) (s : GoodHolding) :
    (o.settle r H ω s).cash false + (o.settle r H ω s).cash true =
      s.cash false + s.cash true := by
  unfold settle
  split_ifs
  · cases o.seller <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> ring
  · rfl

/-- A reverse offer is blocked by an actual guard barrier, or by a
certified first refusal/rival at its specified native test position. -/
def ReverseBarrier (o : TradeTicket N) : Prop :=
  ∃ a, (∀ t ∈ Icc 0 (H : ℝ), r.nativeGuard H ω a false t (o.label a) < 0) ∨
    ∃ w L U, w ≠ o.label a ∧ r.RaceMargin H ω a false (o.index a) w L U

theorem ReverseBarrier.not_assents {o : TradeTicket N} (h : o.ReverseBarrier r H ω) :
    ¬ o.Assents r H ω := by
  rintro ha
  obtain ⟨a, hq | ⟨w, L, U, hne, hm⟩⟩ := h
  · obtain ⟨t, _, _, he⟩ := ha a
    exact (r.native_label_absent H ω a false (o.label a) hq (o.index a))
      (congrArg Prod.snd he)
  · obtain ⟨t, _, he⟩ := hm.native_mark r
    obtain ⟨s, _, _, hs⟩ := ha a
    exact hne (Sum.inl.inj (congrArg Prod.snd (he.symm.trans hs)))

def NoReverse (offers : List (TradeTicket N)) : Prop :=
  ∀ o ∈ offers, o.seller = true → o.ReverseBarrier r H ω

theorem legal_forward {offers : List (TradeTicket N)} (hn : NoReverse r H ω offers)
    {o : TradeTicket N} (ho : o ∈ offers) {s : GoodHolding} (hl : o.Legal r H ω s) :
    o.seller = false := by
  cases he : o.seller
  · rfl
  · exact False.elim ((hn o ho he).not_assents r H ω hl.2.2.2.2)

theorem settle_target {offers : List (TradeTicket N)} (hn : NoReverse r H ω offers)
    {o : TradeTicket N} (ho : o ∈ offers) {s : GoodHolding} (hs : s.owner = true) :
    (o.settle r H ω s).owner = true := by
  unfold settle
  split_ifs with hl
  · simp only [legal_forward r H ω hn ho hl, Bool.not_false]
  · exact hs

def run (offers : List (TradeTicket N)) (s : GoodHolding) : GoodHolding :=
  offers.foldl (fun s o ↦ o.settle r H ω s) s

theorem run_target (offers : List (TradeTicket N)) (s : GoodHolding)
    (hn : NoReverse r H ω offers) (hs : s.owner = true) :
    (run r H ω offers s).owner = true := by
  induction offers generalizing s with
  | nil => exact hs
  | cons o os ih =>
    apply ih
    · exact fun p hp ↦ hn p (List.mem_cons_of_mem o hp)
    · exact settle_target r H ω hn (List.mem_cons_self) hs

theorem run_feasible (offers : List (TradeTicket N)) (s : GoodHolding)
    (hs : ∀ a, 0 ≤ s.cash a) : ∀ a, 0 ≤ (run r H ω offers s).cash a := by
  induction offers generalizing s with
  | nil => exact hs
  | cons o os ih => exact ih _ (o.settle_feasible r H ω s hs)

/-- A native opportunity certificate, rather than a supplied execution
conclusion: a represented forward offer in the actual branch, affordable
after all preceding settlements, and both complete first-event margins. -/
structure Opportunity (offers : List (TradeTicket N)) (s : GoodHolding) where
  before : List (TradeTicket N)
  offer : TradeTicket N
  after : List (TradeTicket N)
  branch : offers = before ++ offer :: after
  seller : offer.seller = false
  represented : offer.represented = true
  nonnegative : 0 ≤ offer.price
  funded : (run r H ω before s).owner = false → offer.price ≤ (run r H ω before s).cash true
  margin : ∀ a, ∃ L U, U ≤ offer.time ∧
    r.RaceMargin H ω a false (offer.index a) (offer.label a) L U

theorem Opportunity.assents {offers : List (TradeTicket N)} {s : GoodHolding}
    (h : Opportunity r H ω offers s) : h.offer.Assents r H ω := by
  intro a
  obtain ⟨L, U, hU, hm⟩ := h.margin a
  obtain ⟨t, ht, he⟩ := hm.native_mark r
  have ht0 : 0 ≤ t := by
    have hslot := (r.records H ω a false).property.1 (h.offer.index a) (h.offer.label a)
      (congrArg Prod.snd he)
    simpa only [he] using hslot
  exact ⟨t, ht0, ht.2.trans hU, he⟩

theorem Opportunity.executes {offers : List (TradeTicket N)} {s : GoodHolding}
    (h : Opportunity r H ω offers s) (hn : NoReverse r H ω offers) :
    (run r H ω offers s).owner = true := by
  have ho : h.offer ∈ offers := by
    apply (congrArg (fun os : List (TradeTicket N) ↦ h.offer ∈ os) h.branch).mpr
    exact List.mem_append_right _ (List.mem_cons_self)
  have hn' : NoReverse r H ω h.after := by
    intro o hm
    apply hn o
    · rw [h.branch]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  rw [h.branch, run, List.foldl_append]
  change (run r H ω h.after (h.offer.settle r H ω (run r H ω h.before s))).owner = true
  apply run_target r H ω _ _ hn'
  cases he : (run r H ω h.before s).owner
  · have hl : h.offer.Legal r H ω (run r H ω h.before s) :=
      ⟨h.represented, h.nonnegative, he.trans h.seller.symm,
        by simpa only [h.seller, Bool.not_false] using h.funded he, h.assents r H ω⟩
    simp only [settle, hl, ite_true, h.seller, Bool.not_false]
  · exact settle_target r H ω hn ho he

end TradeTicket
end
end MindFormal.GroupsWorld
