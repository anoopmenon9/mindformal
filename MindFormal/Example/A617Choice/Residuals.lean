import MindFormal.Example.A617Choice.Continuing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def forecast {N : ℕ} (convex : Bool) (X : PhysicalState N 2 Unit Unit) : ℝ :=
  ∑ i, presence convex (mindTrace X.val i) * mindValue X.val i 0 ()

def residualState {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (V K : ℝ) :
    PhysicalState 3 2 Unit Unit :=
  entered ![3, 1, 1] ![1, a, b]
    (fun i k _ ↦ if k = 0 then (if i = 1 then V else if i = 2 then K else 0) else 0)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> simp_all)

theorem residual_state_winner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {V K : ℝ} (hV : V ≤ 2) (hK : K ≤ 2) (e s : ℝ) (he : 0 < e) (hs : 0 < s)
    (convex c : Bool) :
    NativeWinner ((mind (parameters 3 (by omega) he hs) convex true).reads.guards c
      (residualState ha hb V K))
      ((mind (parameters 3 (by omega) he hs) convex true).reads.scores c
        (residualState ha hb V K)) 0 := by
  refine ⟨?_, ?_, fun j _ _ ↦ Fin.zero_le j⟩
  · cases c <;> norm_num [PhysicalNativeReads.guards, physicalReadState, mind,
      parameters, residualState, entered, score, mindActivity, mindValue]
  · intro j _
    cases c <;> fin_cases j <;>
      norm_num [PhysicalNativeReads.scores, physicalReadState, mind, parameters,
        residualState, entered, score, mindActivity, mindValue] <;> linarith

theorem residual_forecast {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (V K : ℝ)
    (convex : Bool) :
    forecast convex (residualState ha hb V K) =
      presence convex (fun _ ↦ a) * V + presence convex (fun _ ↦ b) * K := by
  simp [forecast, Fin.sum_univ_succ, residualState, entered, presence, mindTrace, mindValue]

/-- Every state in this finite comparison family has the same printed
activity read at the tested code. Trace, stake and context contributions
remain independent coordinates of the actual full forecast. -/
theorem trace_value_context_counterexamples (convex : Bool) :
    (∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (V K : ℝ),
      mindActivity (residualState ha hb V K).val 1 = 1) ∧
    forecast convex (residualState (a := 0) (b := 1) (by norm_num) (by norm_num) 1 0) <
      forecast convex (residualState (a := 1) (b := 1) (by norm_num) (by norm_num) 1 0) ∧
    forecast convex (residualState (a := 1) (b := 1) (by norm_num) (by norm_num) 1 0) <
      forecast convex (residualState (a := 1) (b := 1) (by norm_num) (by norm_num) 2 0) ∧
    forecast convex (residualState (a := 1) (b := 1) (by norm_num) (by norm_num) 1 0) <
      forecast convex (residualState (a := 1) (b := 1) (by norm_num) (by norm_num) 1 1) := by
  refine ⟨fun _ _ _ _ ↦ rfl, ?_⟩
  cases convex <;> norm_num [residual_forecast, presence, Saturation.ratio]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem residual_continuing {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {V K : ℝ} (hV : V ≤ 2) (hK : K ≤ 2) (e s : ℝ) (he : 0 < e) (hs : 0 < s)
    (convex : Bool) (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) :
    Continuing (parameters 3 (by omega) he hs) convex true (residualState ha hb V K)
      (fun _ ↦ 1) (fun _ ↦ by norm_num) G hG 0 0 :=
  continuing _ _ _ _ _ _ G hG _ _
    (residual_state_winner ha hb hV hK e s he hs convex true)
    (residual_state_winner ha hb hV hK e s he hs convex false)

end
end MindFormal.A617Choice.DescriptionFamily
