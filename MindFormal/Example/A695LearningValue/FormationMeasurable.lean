import MindFormal.Example.A695LearningValue.FormationObservable

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem global_state_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (t : ℝ) :
    Measurable (fun ω ↦ (global G hG ω).state t) := by
  have hp := (physicalBrownian_adapted_stopping
    (experiment G hG).data.toPhysicalNoiseData).2.2.2.1
  exact measurable_subtype_coe.comp ((ContinuousMap.measurable_eval t.toNNReal).comp hp)

theorem global_history_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    Measurable (fun ω ↦ ((global G hG ω).toFinite H).coupledHistory) := by
  have hp := (physicalBrownian_adapted_stopping
    (experiment G hG).data.toPhysicalNoiseData).2.1 H
  exact hp.mono (G.filtration.le H) le_rfl

theorem global_input_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (t : ℝ) :
    Measurable (fun ω ↦ (global G hG ω).input t) := by
  let S := (experiment G hG).data.toPhysicalNoiseData
  have hh : Measurable (fun ω ↦
      (((global G hG ω).toFinite t.toNNReal).coupledHistory false).val) :=
    measurable_subtype_coe.comp
      ((measurable_pi_apply false).comp (global_history_measurable G hG t.toNNReal))
  have hword := word_measurable.comp ((measurable_const (a := max t 0)).prodMk
    (actionPast_measurable.comp ((measurable_const (a := max t 0)).prodMk hh)))
  have hg : MeasurableSet {ω | S.Good ω} :=
    G.filtration.le 0 _ (physicalBrownian_good_measurable S)
  change Measurable (fun ω ↦ if S.Good ω then
    word (max t 0) (actionPast (max t 0)
      (((global G hG ω).toFinite t.toNNReal).coupledHistory false).val) else 0)
  exact hword.ite hg measurable_const

theorem global_pulse_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω ↦ (global G hG ω).pulse t) := by
  have hh : Measurable (fun ω ↦
      (((global G hG ω).toFinite t.toNNReal).coupledHistory true).val) :=
    measurable_subtype_coe.comp
      ((measurable_pi_apply true).comp (global_history_measurable G hG t.toNNReal))
  have hp := historyPulse_joint_measurable.comp
    (((measurable_const (a := mind.pause true)).prodMk hh).prodMk
      (measurable_const (a := t)))
  convert hp using 1
  funext ω i
  exact physicalGlobal_pulse_eq _ t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal t ht]⟩ i

theorem native_margin_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    Measurable (fun ω ↦ nativeMargin (global G hG ω) t i) := by
  have hs := global_state_measurable G hG t
  have hu := global_input_measurable G hG t
  have hq := global_pulse_measurable G hG ht
  have hcharge (i : Fin 4) : Measurable (fun ω ↦
      assembledInputs drift ((global G hG ω).input t) ((global G hG ω).pulse t)
        ((global G hG ω).state t) i) := by
    have hv : Measurable (fun ω ↦ mindValue ((global G hG ω).state t) i) := by
      apply Measurable.of_eval
      intro b
      apply Measurable.of_eval
      intro a
      exact (measurable_pi_apply (.inr (.inr (.inl (i,b,a))))).comp hs
    have hd := (Concept.drive_local epsilon).continuous.measurable.comp
      (((measurable_pi_apply i).comp hu).prodMk
        (((measurable_pi_apply i).comp hq).prodMk hv))
    have hr : Measurable (fun ω ↦ mindTrace ((global G hG ω).state t) i ()) :=
      (measurable_pi_apply ((.inr (.inr (.inr (i,())))) : Coord)).comp hs
    have hR := (hr.div ((measurable_const (a := (1 : ℝ))).add hr)).const_mul epsilon
    have hsum : Measurable (fun ω ↦ ∑ j,
        mindRelation ((global G hG ω).state t) i j *
          mindActivity ((global G hG ω).state t) j) :=
      Finset.measurable_sum _ (fun j _ ↦
        ((measurable_pi_apply ((.inl (i,j)) : Coord)).comp hs).mul
          ((measurable_pi_apply ((.inr (.inl j)) : Coord)).comp hs))
    change Measurable (fun ω ↦ max (Concept.drive epsilon
      ((global G hG ω).input t i) ((global G hG ω).pulse t i)
        (mindValue ((global G hG ω).state t) i) +
      epsilon*(mindTrace ((global G hG ω).state t) i () /
        (1+mindTrace ((global G hG ω).state t) i ())) +
      ∑ j, mindRelation ((global G hG ω).state t) i j *
        mindActivity ((global G hG ω).state t) j) 0)
    exact ((hd.add hR).add hsum).max measurable_const
  exact (hcharge i).sub ((measurable_const.add
    (Finset.measurable_sum _ (fun j _ ↦ hcharge j))).const_mul (11/100))

theorem battery_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (m : ℕ) :
    MeasurableSet {ω | battery (global G hG ω) m} := by
  have h0 : 0 ≤ recurrence m := by unfold recurrence; positivity
  have h1 : 0 ≤ recurrence m+1 := by linarith
  have h2 : 0 ≤ recurrence m+2 := by linarith
  have h3 : 0 ≤ recurrence m+3 := by linarith
  exact (measurableSet_lt measurable_const (native_margin_measurable G hG h0 2)).inter
    ((measurableSet_lt (native_margin_measurable G hG h1 2) measurable_const).inter
      ((measurableSet_lt (native_margin_measurable G hG h2 2) measurable_const).inter
        ((measurableSet_lt measurable_const (native_margin_measurable G hG h3 0)).inter
          (measurableSet_lt measurable_const (native_margin_measurable G hG h3 1)))))

theorem formedBy_measurable (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (K : ℕ) :
    MeasurableSet {ω | formedBy (global G hG ω) K} := by
  change MeasurableSet {ω | ∃ m, m < K ∧ battery (global G hG ω) m}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro m
  by_cases hm : m < K
  · simpa only [hm,true_and] using battery_measurable G hG m
  · simp only [hm,false_and,Set.ofPred_false,MeasurableSet.empty]

end
end MindFormal.A695LearningValue.Formation
