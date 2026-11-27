import MindFormal.Run.GroupsWorld.TradeLedger
import MindFormal.Run.GroupsWorld.ObservedPrimitive
import MindFormal.Run.GroupsWorld.TargetOwner
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Finite native one-good protocols and their certified survivor bounds.
Opportunity certificates contain actual race inequalities and funding;
execution and no reversal are proved by the mechanical ledger. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

structure NativeTradeProtocol (r : ObservedContinuation μ ℱ Bool N n V Λ J) where
  cut : ℕ → Ω → ℝ≥0
  cut_measurable : ∀ k, Measurable (cut k)
  cut_stopping : ∀ k, IsStoppingTime ℱ (fun ω ↦ (cut k ω : WithTop ℝ≥0))
  cut_monotone : ∀ ω, Monotone fun k ↦ cut k ω
  book : ℕ → Ω → List (TradeTicket N)
  chronological : ∀ k ω, (book k ω).Pairwise (fun o p ↦ o.time ≤ p.time)
  ticket_window : ∀ k ω o, o ∈ book k ω → cut k ω ≤ o.time ∧ o.time ≤ cut (k + 1) ω
  initial : Ω → GoodHolding
  funded : ∀ ω a, 0 ≤ (initial ω).cash a

namespace NativeTradeProtocol
variable {r : ObservedContinuation μ ℱ Bool N n V Λ J} (P : NativeTradeProtocol r)

def state : ℕ → Ω → GoodHolding
  | 0, ω => P.initial ω
  | k + 1, ω => TradeTicket.run r (P.cut (k + 1) ω) ω (P.book k ω) (state k ω)

def owner (k : ℕ) (ω : Ω) : Bool := (P.state k ω).owner

omit [IsProbabilityMeasure μ] in
theorem state_funded (k : ℕ) (ω : Ω) : ∀ a, 0 ≤ (P.state k ω).cash a := by
  induction k with
  | zero => exact P.funded ω
  | succ k ih => exact TradeTicket.run_feasible r _ ω _ _ ih

/-- Both the guard-barrier and actual first-refusal alternatives are
native certificates, including all past writes and returned inputs. -/
def Certified (failed : ℕ → Set Ω) : Prop :=
  ∀ k ω, ω ∉ failed (k + 1) →
    TradeTicket.NoReverse r (P.cut (k + 1) ω) ω (P.book k ω)

omit [IsProbabilityMeasure μ] in
theorem certified_no_reversal {failed : ℕ → Set Ω} (h : P.Certified failed)
    (k : ℕ) (ω : Ω) (hf : ω ∉ failed (k + 1)) (ht : P.owner k ω = true) :
    P.owner (k + 1) ω = true :=
  TradeTicket.run_target r _ ω _ _ (h k ω hf) ht

omit [IsProbabilityMeasure μ] in
/-- This applies to every intermediate physical-time prefix, rather
than only comparing the two ownerships at block endpoints. -/
theorem certified_prefix_no_reversal {failed : ℕ → Set Ω} (h : P.Certified failed)
    (k : ℕ) (ω : Ω) (hf : ω ∉ failed (k + 1)) (ht : P.owner k ω = true)
    (t : ℝ≥0) :
    (TradeTicket.run r (P.cut (k + 1) ω) ω
      ((P.book k ω).filter (fun o ↦ decide (o.time ≤ t))) (P.state k ω)).owner = true := by
  apply TradeTicket.run_target r _ ω _ _ _ ht
  intro o ho
  exact h k ω hf o (List.mem_of_mem_filter ho)

omit [IsProbabilityMeasure μ] in
theorem certified_execution {failed : ℕ → Set Ω} (h : P.Certified failed)
    (k : ℕ) (ω : Ω) (hf : ω ∉ failed (k + 1))
    (ho : Nonempty (TradeTicket.Opportunity r (P.cut (k + 1) ω) ω
      (P.book k ω) (P.state k ω))) : P.owner (k + 1) ω = true :=
  ho.elim fun ho ↦ ho.executes r _ ω (h k ω hf)

variable {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

/-- The success set is read from the actual finite offer record. A
certificate supplies native margins on that event, never an executed owner. -/
theorem target_owner_bound (c : r.InputCoding) (enter : ℕ → Ω → X)
    (marks : ℕ → Ω → Mark) (success : ℕ → Set (OfferRecord Bool N n V Λ Mark))
    (entryBefore deadlineClosed : Bool) (failed : ℕ → Set Ω) (p : ℕ → ℝ)
    (he : ∀ k, Measurable (enter k)) (hm : ∀ k, Measurable (marks k))
    (hS : ∀ k, MeasurableSet (success k))
    (hE : ∀ k, MeasurableSet[MeasurableSpace.comap (enter k) inferInstance]
      (certifiedSurvivor P.owner failed true k))
    (hfail : Monotone failed) (hcert : P.Certified failed)
    (hop : ∀ k ω, ω ∉ failed (k + 1) →
      r.offerRecord (P.cut k) (fun ω ↦ P.cut (k + 1) ω) (marks k)
        entryBefore deadlineClosed ω ∈ success k →
      Nonempty (TradeTicket.Opportunity r (P.cut (k + 1) ω) ω
        (P.book k ω) (P.state k ω)))
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hh : ∀ k, ∀ᵐ ω ∂μ, ω ∈ certifiedSurvivor P.owner failed true k → p k ≤
      (r.offerKernel c (enter k) (P.cut k) (fun ω ↦ P.cut (k + 1) ω)
        (marks k) entryBefore deadlineClosed (enter k ω)).real (success k))
    (m : ℕ) {epsilon : ℝ} (hf : μ.real (failed m) ≤ epsilon) :
    μ.real {ω | P.owner m ω ≠ true} ≤ (∏ k ∈ Finset.range m, (1 - p k)) + epsilon := by
  apply actual_target_owner_bound P.owner failed true enter
    (fun k ↦ r.offerCode c (P.cut k) (fun ω ↦ P.cut (k + 1) ω) (marks k))
    (fun _ ↦ decodeOffer c.decode entryBefore deadlineClosed) success p he
    (fun k ↦ r.measurable_offerCode c (P.cut_measurable k)
      (WithTop.measurable_coe.comp (P.cut_measurable (k + 1))) (hm k))
    (fun _ ↦ measurable_decodeOffer c.measurable_decode _ _) hS hE hfail
    (P.certified_no_reversal hcert) _ hp hh m hf
  intro k ω hfω hsuccess
  apply P.certified_execution hcert k ω hfω
  apply hop k ω hfω
  have hid := congrFun (r.decodeOffer_identifies c (P.cut k)
    (fun ω ↦ P.cut (k + 1) ω) (marks k) entryBefore deadlineClosed) ω
  exact hid ▸ hsuccess

omit [MeasurableSpace X] [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark] in
theorem initial_target_bound (failed : ℕ → Set Ω) (hfail : Monotone failed)
    (hcert : P.Certified failed) (hi : ∀ ω, (P.initial ω).owner = true)
    (m : ℕ) {epsilon : ℝ} (hf : μ.real (failed m) ≤ epsilon) :
    μ.real {ω | P.owner m ω ≠ true} ≤ epsilon :=
  actual_target_owner_no_reversal P.owner failed true hfail hi
    (P.certified_no_reversal hcert) m hf

end NativeTradeProtocol
end
end MindFormal.GroupsWorld
