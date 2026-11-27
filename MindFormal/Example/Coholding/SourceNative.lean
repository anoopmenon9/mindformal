import MindFormal.Example.Coholding.SourceEvent
import MindFormal.Run.FiniteReference.Native
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: derive the source's native records from its exact starts and
the proved full-state enclosure. Awareness and Y, all output rivals, fixed
ties, subsequent releases and the half-open focus pulse are retained. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fixed_native_scores (joint : Bool) (e : ℝ) (z : PhysicalState 3 1 Unit Unit) (i : Fin 3) :
    (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores true z i =
      mindActivity z.val i ∧
    (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores false z i =
      mindActivity z.val i := by
  simp [mind,RationalMind.toInstance,data,PhysicalNativeReads.scores,
    RationalMind.readMap,linearRead,physicalReadState]

theorem native_initial_focus (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    ((((experiment joint e he G hG).supportHistory ω).native shortHorizon true).search 0).event =
      some (0,0) := by
  let X := (experiment joint e he G hG).supportHistory ω
  let S := X.native shortHorizon true
  have hx : X.state 0 = (start joint epsilon).val := physicalGlobal_state_zero X
  have hfirst := native_search_at_release (S.search 0) 0
    (by rw [S.initial_release]; exact shortHorizon.coe_nonneg)
    (by
      rw [S.initial_release]
      change 0 ≤ (mind joint epsilon epsilon_positive epsilon_admissible e).reads.guards true (X.realPath 0) 0
      rw [(native_guards joint epsilon epsilon_positive epsilon_admissible e (X.realPath 0) 0).1]
      change 0 ≤ min (mindActivity (X.state 0) 0-1/20) (mindActivity (X.state 0) 0-1/20)
      rw [hx]
      norm_num [mindActivity,start,initialQ])
    (by
      intro i _
      rw [S.initial_release]
      change (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores true (X.realPath 0) i ≤
        (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores true (X.realPath 0) 0
      rw [(fixed_native_scores joint e (X.realPath 0) i).1,(fixed_native_scores joint e (X.realPath 0) 0).1]
      change mindActivity (X.state 0) i ≤ mindActivity (X.state 0) 0
      rw [hx]
      fin_cases i <;> cases joint <;> norm_num [mindActivity,start,initialQ])
    (by intro i _ _; exact Fin.zero_le i)
  simpa only [S.initial_release] using hfirst

theorem native_focus_window (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    (((experiment joint e he G hG).supportHistory ω).native shortHorizon true).release 1 = 1 ∧
    (∀ m : ℕ, 0 < m →
      ((((experiment joint e he G hG).supportHistory ω).native shortHorizon true).search m).event = none) ∧
    ∀ t ∈ Icc (0 : ℝ) shortHorizon,
      ((experiment joint e he G hG).supportHistory ω).pulse t = heldMode (some 0) := by
  let X := (experiment joint e he G hG).supportHistory ω
  let S := X.native shortHorizon true
  have hp : X.pause true = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
  have hH : (shortHorizon : ℝ) < X.pause true := by
    rw [hp,short_horizon_value]
    norm_num [epsilon]
  have hf := native_initial_focus joint e he G hG ω
  have hr := native_short_records S 0 hf hH
  refine ⟨hr.1.trans hp,hr.2,?_⟩
  intro t ht
  funext i
  rw [physicalGlobal_native_focus_field X shortHorizon t ht i]
  exact congrFun (native_short_pulse S 0 hf hH t ht) i

theorem native_no_actions (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap) :
    ∀ m : ℕ,
      ((((experiment joint e he G hG).supportHistory ω).native shortHorizon false).search m).event = none := by
  let X := (experiment joint e he G hG).supportHistory ω
  apply native_schedule_quiet (X.native shortHorizon false)
  intro t ht _ i
  have hh := window_box epsilon_positive.le epsilon_small (⟨t,ht⟩ : HorizonTime (shortHorizon : ℝ))
  have hr := coordinate_bounds joint hh.1 hh.2 (.inr (.inl i))
  have hn : |mindActivity (X.state t) i-mindActivity (approximate joint epsilon t) i| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,X,
      ContinuousMap.coe_mk] using
      (norm_le_pi_norm _ (.inr (.inl i))).trans (hclose ⟨t,ht⟩)
  have hc : errorCap < 1/5 := by norm_num [errorCap,epsilon]
  change (mind joint epsilon epsilon_positive epsilon_admissible e).reads.guards false (X.realPath t) i < 0
  rw [(native_guards joint epsilon epsilon_positive epsilon_admissible e (X.realPath t) i).2]
  split_ifs
  · change mindActivity (X.state t) i-1 < 0
    have hx := hr.2
    change mindActivity (approximate joint (epsilon : ℝ) t) i ≤ 1/5 at hx
    linarith [(abs_le.mp hn).2]
  · norm_num

theorem actual_awareness_and_Y (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t : HorizonTime (shortHorizon : ℝ),
      ‖((experiment joint e he G hG).supportHistory ω).state t-
        (reference joint epsilon epsilon_positive.le epsilon_small).path t‖ ≤ errorCap)
    (t : HorizonTime (shortHorizon : ℝ)) (i : Fin 3) (hi : joint = true ∨ i = 0) :
    1/20 < mindActivity (((experiment joint e he G hG).supportHistory ω).state t) i ∧
    1/20 < (mind joint epsilon epsilon_positive epsilon_admissible e).reads.scores true
      (((experiment joint e he G hG).supportHistory ω).realPath t) i := by
  let X := (experiment joint e he G hG).supportHistory ω
  have hh := window_box epsilon_positive.le epsilon_small t
  have hr := held_activity_bounds joint hh.1 hh.2 i hi
  have hn : |mindActivity (X.state t) i-mindActivity (approximate joint epsilon t) i| ≤ errorCap := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,reference,referencePath,mindActivity,X,
      ContinuousMap.coe_mk] using
      (norm_le_pi_norm _ (.inr (.inl i))).trans (hclose t)
  have hc : errorCap < 1/1000 := by norm_num [errorCap,epsilon]
  have hx : 1/20 < mindActivity (X.state t) i := by linarith [hr.1,(abs_le.mp hn).1]
  exact ⟨hx,by rw [(fixed_native_scores joint e (X.realPath t) i).1]; exact hx⟩

end
end MindFormal.CoholdingSource
