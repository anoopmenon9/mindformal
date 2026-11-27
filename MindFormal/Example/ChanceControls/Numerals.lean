import MindFormal.Example.ChanceControls.Targets
set_option linter.style.header false

/-! The additional fraction numerals have a literal positive input code
in both labelled preparations. Money is already represented by the common
prize input code. No arithmetic answer is a response-law premise. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem numeral_at (p : Plan) {j : Trial} {t : ℝ} (ht : t ∈ stageWindow j) :
    numeralSignal p t = chance (high (pair p j))+2*chance (low (pair p j)) := by
  unfold numeralSignal
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left ht
  · intro k _ hkj
    exact ite_eq_right (fun hk ↦ hkj (stage_disjoint hk ht))
  · simp

theorem numeral_positive (p : Plan) {j : Trial} {t : ℝ} (ht : t ∈ stageWindow j) :
    0 < small*numeralSignal p t := by
  rw [numeral_at p ht]
  exact mul_pos small_pos (by
    have hh := (chance_bounds (high (pair p j))).1
    have hl := (chance_bounds (low (pair p j))).1
    linarith)

theorem numeral_read (p : Plan) {j : Trial} {t : ℝ} (ht : t ∈ stageWindow j)
    (h : FiniteActionHistory Content) :
    inputRead 2 p (t,h) 7 = small*numeralSignal p t ∧
      inputRead 3 p (t,h) 7 = small*numeralSignal p t := by
  have hd : displayed p t 7 = 0 := by
    rw [displayed_at p ht]
    cases hs : side p j <;> simp [support, contrastContent, hs]
  constructor <;> simp [inputRead, returned, presentation, labels, hd]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

theorem actual_numeral (z : Preparation) (hz : z = 2 ∨ z = 3) (p : Plan) (ω : Ω)
    (hω : GoodRun G hG z p ω) {j : Trial} {t : ℝ} (ht : t ∈ stageWindow j) :
    ((experiment G hG z p).supportHistory ω).input t 7 = small*numeralSignal p t ∧
      0 < ((experiment G hG z p).supportHistory ω).input t 7 := by
  have ht0 : 0 ≤ t := by
    have h := (query_horizon j).1
    dsimp [stageWindow, prepStart] at ht
    linarith [ht.1]
  have he := constructed_input_formula (experiment G hG z p).own.data.toPhysicalNoiseData
    t.toNNReal ω
  rw [ite_eq_left hω.1] at he
  let R := (experiment G hG z p).supportHistory ω
  let hist := actionPast t.toNNReal (((R).toFinite t.toNNReal).coupledHistory false).val
  change R.input t.toNNReal = inputRead z p ((t.toNNReal : ℝ),hist) at he
  have hc : R.input t 7 = small*numeralSignal p t := by
    have hp := numeral_read p ht hist
    have htR := Real.coe_toNNReal t ht0
    rw [htR] at he
    have hf := congrFun he 7
    rcases hz with rfl | rfl
    · exact hf.trans hp.1
    · exact hf.trans hp.2
  exact ⟨hc, by rw [hc]; exact numeral_positive p ht⟩

end
end MindFormal.ChanceControls.Native
