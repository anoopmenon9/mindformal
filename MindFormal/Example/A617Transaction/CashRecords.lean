import MindFormal.Example.A617Transaction.CashWorld
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Countercases
noncomputable section
open Set MeasureTheory ContractPresentation RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared test starts with no prior received cash in either arm.
This is computed from its actual strict-past record, not a new matching
hypothesis on the outcomes. -/
theorem cash_initial_input (ε : ℝ) (hε : 0 < ε) (c : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ((cashExperiment ε hε c G hG).supportHistory ω).input 0 10=0 ∧
      ((cashExperiment ε hε c G hG).supportHistory ω).input 0 11=0 := by
  let E := cashExperiment ε hε c G hG
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
  let R := E.supportHistory ω
  let h := ((R.toFinite 0).coupledHistory false).val
  have hz : ((actionPast 0 h).val 0).2=Sum.inr () := by
    change (if (E.supportRecord 0 false 0 ω).1<0 then E.supportRecord 0 false 0 ω else emptyActionSlot (Fin 12)).2=_
    rw [cash_first]
    norm_num [emptyActionSlot]
  have hi : nextIndex (actionPast 0 h)=0 := by
    apply le_antisymm _ (Nat.zero_le _)
    let : DecidableEq (Fin 12) := fun a b ↦ Classical.propDecidable (a=b)
    exact Nat.find_min' (exists_empty _) hz
  have hm : cashMark (actionPast 0 h)=none := by simp [cashMark,hi]
  have hin : R.input 0=cashPacket c none := by
    rw [physicalGlobal_input_eq R 0 0 (by simp)]
    unfold PhysicalWorld.input
    rw [max_self]
    change (if E.own.data.toPhysicalNoiseData.Good ω then
      cashPacket c (cashMark (actionPast 0 h)) else 0)=_
    rw [ite_eq_left hω,hm]
  rw [hin]
  simp [cashPacket]

def acceptance (ε : ℝ) (hε : 0 < ε) (c : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) : ℝ :=
  G.μ.real {ω | (cashExperiment ε hε c G hG).supportRecord H false 0 ω=(0,Sum.inl 0)}

theorem acceptance_exact (ε : ℝ) (hε : 0 < ε) (c : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    acceptance ε hε c G hG H=if c then 0 else 1 := by
  let := G.probability
  cases c <;> simp [acceptance,cash_first,favored]

/-- The legal owner and elicitation label can be held fixed while the
received context reverses the observed ownership-frequency gap. -/
def ownershipGap (ε : ℝ) (hε : 0 < ε) (context : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) : ℝ :=
  acceptance ε hε context G hG H-acceptance ε hε (!context) G hG H

theorem ownership_gap_signs (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ownershipGap ε hε false G hG H=1 ∧ ownershipGap ε hε true G hG H= -1 := by
  simp [ownershipGap,acceptance_exact]

end
end MindFormal.A617Transaction.Countercases
