import MindTag
import MindFormal.Example.A617Transaction.CashRecords
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory Countercases ContractPresentation
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The entire entering value bank, hence every numerical ranking, is
identical. The two actual IV and V records have opposite first labels.
The admitted original-noise experiment continues after those releases. -/
@[clause "17.8" 6]
theorem result_17_8_6_L619 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    (∀ ω c i b a, mindValue (((cashExperiment ε hε c G hG).supportHistory ω).state 0) i b a=0) ∧
    (∀ ω clock, (cashExperiment ε hε false G hG).supportRecord H clock 0 ω=(0,Sum.inl 0) ∧
      (cashExperiment ε hε true G hG).supportRecord H clock 0 ω=(0,Sum.inl 1)) := by
  exact ⟨fun ω ↦ (bank_and_native_countercase ε hε G hG ω H).1,
    fun ω ↦ (bank_and_native_countercase ε hε G hG ω H).2⟩

/-- Legal ownership and the elicitation instrument are bookkeeping fields.
A received-context protocol supplies each arm's actual native experiment.
Holding those fields fixed does not hold the received contexts fixed. -/
structure OwnershipProtocol where
  legalOwner : Fin 2
  elicitation : Bool
  ownedContext : Bool

def ownershipProtocol (owner : Fin 2) (instrument context : Bool) : OwnershipProtocol :=
  ⟨owner,instrument,context⟩

def nativeOwnershipGap (P : OwnershipProtocol) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) : ℝ :=
  ownershipGap ε hε P.ownedContext G hG H

/-- At the same assignment and elicitation, two full received-context
protocols have opposite actual keeping-frequency gaps. No monetary cutoff
or favorable learned bank is postulated. -/
@[clause "17.11" 5]
theorem result_17_11_5_L619 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (owner : Fin 2) (instrument : Bool) :
    let P := ownershipProtocol owner instrument false
    let Q := ownershipProtocol owner instrument true
    P.legalOwner=Q.legalOwner ∧ P.elicitation=Q.elicitation ∧
      nativeOwnershipGap P ε hε G hG H=1 ∧ nativeOwnershipGap Q ε hε G hG H= -1 ∧
      (∀ ω clock, (cashExperiment ε hε false G hG).supportRecord H clock 0 ω=(0,Sum.inl 0) ∧
        (cashExperiment ε hε true G hG).supportRecord H clock 0 ω=(0,Sum.inl 1)) := by
  exact ⟨rfl,rfl,(ownership_gap_signs ε hε G hG H).1,
    (ownership_gap_signs ε hε G hG H).2,
    fun ω ↦ (bank_and_native_countercase ε hε G hG ω H).2⟩

/-- Cash-only returns pay a positive share on acceptance, zero on refusal,
and no primary cost. Both arms have matched prior cash at the declared
entry and zero value banks. Actual native acceptance nevertheless ranges
from zero to one with the other received context. In particular the cash
rules alone cannot establish the learned differential refusal effect. -/
@[clause "17.13" 6]
theorem result_17_13_6_L619 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    (∀ c c' mark, cashPacket c mark 10=cashPacket c' mark 10 ∧
      cashPacket c mark 11=cashPacket c' mark 11 ∧
      cashPacket c none 10=0 ∧ cashPacket c (some false) 10=0 ∧
      cashPacket c (some true) 10=1/4) ∧
    (∀ c, ∀ᵐ ω ∂G.μ, ((cashExperiment ε hε c G hG).supportHistory ω).input 0 10=0 ∧
      ((cashExperiment ε hε c G hG).supportHistory ω).input 0 11=0) ∧
    acceptance ε hε false G hG H=1 ∧ acceptance ε hε true G hG H=0 ∧
    (∀ ω clock, (cashExperiment ε hε false G hG).supportRecord H clock 0 ω=(0,Sum.inl 0) ∧
      (cashExperiment ε hε true G hG).supportRecord H clock 0 ω=(0,Sum.inl 1)) := by
  exact ⟨matched_cash, (fun c ↦ cash_initial_input ε hε c G hG),
    acceptance_exact ε hε false G hG H, acceptance_exact ε hε true G hG H,
    fun ω ↦ (bank_and_native_countercase ε hε G hG ω H).2⟩

end
end MindFormal.A617Transaction
