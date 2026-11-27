import MindFormal.Example.A641Awareness.PopulationGroup

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def populationGroupState (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) (t : ℝ) : MindState (Fin 1) 2 Unit Unit :=
  ((populationGroup P G hG s hs α ω).path true t.toNNReal).val

theorem population_group_state (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) (t : ℝ) :
    populationGroupState P G hG s hs α ω t=
      (withReadBar (populationNative P G hG s hs ω) α).state t := by
  unfold populationGroupState
  rw [physicalGroupGlobal_path_eq (populationGroup P G hG s hs α ω) t.toNNReal t.toNNReal
    le_rfl true,(population_group_identification P G hG s hs α ω t.toNNReal).2 true]
  change (((withReadBar (populationNative P G hG s hs ω) α).toFinite t.toNNReal).coupledPath
    ⟨t.toNNReal,t.toNNReal.coe_nonneg,le_rfl⟩).val=_
  rw [← physicalGlobal_path_eq (withReadBar (populationNative P G hG s hs ω) α)
    t.toNNReal t.toNNReal le_rfl]
  rfl

/-- The sender's generated receipt is present in the actual group record,
strictly after its actual first V act, for every horizon and both signs. -/
theorem population_group_receipt (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (α : ℝ) (ω : Ω) (H : ℝ≥0) (t : ℝ) :
    firstReceipt (actionPast t
      ((((populationGroup P G hG s hs α ω).toFinite H).history (false,false)).val))=
      if 0 < t then 1 else 0 := by
  rw [(population_group_identification P G hG s hs α ω H).1]
  exact actual_first_receipt P G hG ω H t

theorem population_group_nonorders (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity (populationGroupState P G hG 1 (by norm_num) q ω
        (1/((n:ℝ)+1))) 0}) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity (populationGroupState P G hG (-1) (by norm_num) q ω
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0}) := by
  simpa only [population_group_state] using population_membership_both_directions P G hG

end
end MindFormal.A641Awareness.ParameterFamily
