import MindFormal.Example.A695LearningValue.FormationReads
import MindFormal.Example.A695LearningValue.FormationWorld
import MindFormal.Run.A595Carried.FirstReturn

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem first_event (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (H : ℝ≥0) (c : Bool) :
    (((global G hG ω).native H c).search 0).event=some (0,3) := by
  let D := global G hG ω
  have hs : D.realPath 0 = start := by
    apply Subtype.ext
    exact physicalGlobal_state_zero D
  have hg (i : Fin 4) : (0 ≤ D.reads.guards c (D.realPath 0) i ↔ i=3) := by
    rw [hs]
    apply guard_margin false (t := 0)
    rw [state_zero]
    norm_num [start]
  apply (native_event_iff ((D.native H c).search 0) 3).mpr
  refine ⟨?_,H.coe_nonneg,(hg 3).mpr rfl,?_,?_,?_⟩
  · rw [(D.native H c).initial_release]
  · intro s hs hlt j
    rw [(D.native H c).initial_release] at hs
    linarith
  · intro j hj
    have he := (hg j).mp hj
    subst j
    exact le_rfl
  · intro j hj _
    exact ((hg j).mp hj).symm.le

/-- The branch is computed from the run's own first act, including its
strict-past erasure. Consequently this single global run receives the fixed
stream on every finite horizon and throughout its future. -/
theorem actual_input (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (hg : (experiment G hG).data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) : (global G hG ω).input t=input t := by
  let S := (experiment G hG).data.toPhysicalNoiseData
  let D := global G hG ω
  let a : ℝ≥0 := ⟨t,ht⟩
  have hf := constructed_input_formula S a ω
  rw [ite_eq_left hg] at hf
  change D.input t = _ at hf
  rw [hf]
  change word t (actionPast t ((D.toFinite a).coupledHistory false).val)=input t
  by_cases hn : nextSlot t
  · apply word_first
    have hp : 0<t := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1 / 2) hn.1
    rw [A595Carried.finite_history_native]
    have he : ((D.native a false).search 0).event=some (0,3) := first_event G hG ω a false
    simp [actionPast,nativeActionHistory,he,hp]
  · funext i
    fin_cases i <;> simp [word,input,hn]

theorem action_changes_next_slot :
    word (1 / 2) (A595Carried.firstRecord 3) 3 ≠
      word (1 / 2) (A595Carried.firstRecord 0) 3 := by
  norm_num [word,nextSlot,A595Carried.firstRecord]

end
end MindFormal.A695LearningValue.Formation
