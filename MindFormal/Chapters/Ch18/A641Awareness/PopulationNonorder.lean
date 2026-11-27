import MindTag
import MindFormal.Example.A641Awareness.PopulationWitness

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A physically added member gives no unconditional awareness advantage.
Two primitive native group worlds, using opposite signed receipts from the
added sender's actual first V act, produce both awareness directions on
nonnull events at fixed positive bars and fixed finite times. The entering
recipient, original innovations and all complete writers match the isolated
recipient; both group clocks and the causal returns are solved internally. -/
@[clause "23.6" 58]
theorem result_23_6_58_L645 (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∀ (s : ℝ) (hs : s ∈ Icc (-1) 1) (α : ℝ) (ω : Ω) (H : ℝ≥0) (t : ℝ),
      firstReceipt (actionPast t
        ((((populationGroup P G hG s hs α ω).toFinite H).history (false,false)).val))=
        if 0 < t then 1 else 0) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity (populationGroupState P G hG 1 (by norm_num) q ω
        (1/((n:ℝ)+1))) 0}) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity (populationGroupState P G hG (-1) (by norm_num) q ω
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0}) :=
  ⟨population_group_receipt P G hG,population_group_nonorders P G hG⟩

end
end MindFormal.A641Awareness.ParameterFamily
