import MindFormal.Example.ContractPresentation.CounterStates
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exact_input_zero (ε : ℝ) (hε : 0 < ε) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (exactExperiment ε hε reverse G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((exactExperiment ε hε reverse G hG).supportHistory ω).input 0 =
      presentation reverse false none := by
  let E := exactExperiment ε hε reverse G hG
  let R := E.supportHistory ω
  let h := ((R.toFinite 0).coupledHistory false).val
  have hs : ((actionPast 0 h).val 0).2 = Sum.inr () := by
    change (if (E.supportRecord 0 false 0 ω).1<0
      then E.supportRecord 0 false 0 ω else emptyActionSlot (Fin 12)).2 = _
    rw [exact_first]
    norm_num [emptyActionSlot]
  have hi : nextIndex (actionPast 0 h) ≤ 1 := by
    let : DecidableEq (Fin 12) := fun a b ↦ Classical.propDecidable (a=b)
    exact (Nat.find_min' (exists_empty _) hs).trans (by norm_num)
  have hm : returnMark (actionPast 0 h) = none := by rw [returnMark,ite_eq_left hi]
  change R.input 0 = _
  rw [physicalGlobal_input_eq R 0 0 (by simp)]
  unfold PhysicalWorld.input
  rw [max_self]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation reverse false (returnMark (actionPast 0 h)) else 0) = _
  rw [ite_eq_left hω,hm]

/-- The entire two-kind goods bank agrees, while the original first accepting
marks disagree with probability one in their complete finite continuations. -/
theorem equal_goods_different_acceptance (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ ω, (∀ i b a, mindValue (((exactExperiment ε hε false G hG).supportHistory ω).state 0) i b a =
      mindValue (((exactExperiment ε hε true G hG).supportHistory ω).state 0) i b a) ∧
    (exactExperiment ε hε false G hG).supportRecord 3 false 0 ω = (0,Sum.inl 0) ∧
    (exactExperiment ε hε true G hG).supportRecord 3 false 0 ω = (0,Sum.inl 1) := by
  intro ω
  refine ⟨?_,by simpa [favored] using exact_first ε hε false false G hG ω 3,
    by simpa [favored] using exact_first ε hε true false G hG ω 3⟩
  intro i b a
  rw [exact_start,exact_start]
  rfl

/-- Exact *entering* prediction is the pointwise condition of TX1 paragraph 4.
Both preparations meet it on a common full-measure event, still have a strictly
positive binding writer, and execute opposite actual first acceptance marks.
No pathwise constant relation/value bank or zero-noise interval is asserted. -/
theorem exact_predictions_different_acceptance (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ reverse : Bool, (∀ i, actualError
          ((exactExperiment ε hε reverse G hG).supportHistory ω) i 0 = 0) ∧
        let R := (exactExperiment ε hε reverse G hG).supportHistory ω
        0 < assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0)
          (.inl (opposed reverse,opposed reverse))) ∧
      (exactExperiment ε hε false G hG).supportRecord 3 false 0 ω = (0,Sum.inl 0) ∧
      (exactExperiment ε hε true G hG).supportRecord 3 false 0 ω = (0,Sum.inl 1) := by
  have h0 := physicalBrownian_good_ae
    (exactExperiment ε hε false G hG).own.data.toPhysicalNoiseData
  have h1 := physicalBrownian_good_ae
    (exactExperiment ε hε true G hG).own.data.toPhysicalNoiseData
  filter_upwards [h0,h1] with ω hω0 hω1
  refine ⟨?_,(equal_goods_different_acceptance ε hε G hG ω).2⟩
  intro reverse
  have hω : (exactExperiment ε hε reverse G hG).own.data.toPhysicalNoiseData.Good ω := by
    cases reverse
    · exact hω0
    · exact hω1
  have hu := exact_input_zero ε hε reverse G hG ω hω
  exact ⟨exact_prediction ε hε reverse G hG ω hu,exact_binding ε hε reverse G hG ω hu⟩

end
end MindFormal.ContractPresentation
