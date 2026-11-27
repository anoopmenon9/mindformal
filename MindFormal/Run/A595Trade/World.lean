import MindFormal.Run.A595Trade.Receipts
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

/-! Reusable F4 contract. A finite population supplies admitted minds on
one original ground, initial feasible cash/inventory, a represented offer
list, and the institution's sensory encoding of settled holdings. This
module constructs a bounded joint progressive legal world from those data.
Its input is evaluated on strict-past native action records. Protocol then
uses complete histories (both clocks, residual releases and pulse expiry)
and native first-race certificates to derive executions and rank progress.
Consumers choose calendars or conditional opportunities; success is not a
field of this world. No restriction on the original source type is imposed. -/

namespace MindFormal.A595Trade
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {N : ℕ} {M : Fin N → ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

def ledgerWorld (sensed : (a : Fin N) → Finset (Fin (M a)))
    (offers : List (Ticket M)) (initial : Ledger N)
    (delivery : Ledger N → GroupInput (Fin N) M)
    (hn : ∀ s, 0 ≤ delivery s)
    (ho : ∀ s a i, i ∉ sensed a → delivery s a i = 0) : PrimitiveWorld μ ℱ sensed where
  emit := fun _ h _ ↦ delivery (Ticket.run offers h initial)
  joint := by
    let past : ℝ≥0 × (ActionHistories (Fin N) M × Ω) → Histories M :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact Ticket.run_measurable hp delivery offers initial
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
    exact Ticket.run_measurable hp delivery offers initial
  common_bound := .of_forall fun _ _ _ ↦
    ⟨max 0 (Ticket.runBound delivery offers initial), le_max_left _ _, fun _ _ ↦
      (Ticket.run_bound delivery offers initial _).trans (le_max_right _ _)⟩
  nonnegative := fun _ _ _ ↦ hn _
  off_sensed := fun _ _ _ a i hi ↦ ho _ a i hi

theorem legal_receipt_conservation (offers : List (Ticket M)) (initial : Ledger N)
    (h : ActionHistories (Fin N) M) (t : ℝ≥0) :
    (Ticket.run offers (fun a ↦ actionPast t (h a).val) initial).holders.card =
      initial.holders.card ∧
    (∑ a, (Ticket.run offers (fun a ↦ actionPast t (h a).val) initial).cash a) =
      ∑ a, initial.cash a := Ticket.run_conservation offers _ initial

end
end MindFormal.A595Trade
