import MindFormal.Example.A695LearningValue.FormationPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem attention_read (y : PhysicalState 4 2 Unit Unit) (i : Fin 4) :
    mind.reads.attention (physicalReadState i y) = mindActivity y.val i +
      epsilon * (mindValue y.val i 0 () - mindValue y.val i 1 ()) := by
  norm_num [mind,A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,data,
    physicalReadState,epsilon,Fin.sum_univ_two]
  ring

theorem output_read (y : PhysicalState 4 2 Unit Unit) (i : Fin 4) :
    mind.reads.output (physicalReadState i y) = mindActivity y.val i +
      epsilon * (mindValue y.val i 0 () - 2 * mindValue y.val i 1 ()) := by
  norm_num [mind,A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,data,
    physicalReadState,epsilon,Fin.sum_univ_two]
  ring

/-- Strict awareness, focus and masked-action margins throughout either
prescribed path. All rivals and both value coordinates are included. -/
theorem guard_margin (pass : Bool) {t : ℝ}
    (y : PhysicalState 4 2 Unit Unit) (hy : ‖y.val - state pass t‖ ≤ 1 / 10)
    (c : Bool) (i : Fin 4) : (0 ≤ mind.reads.guards c y i ↔ i=3) := by
  have he (k : Coord) : |y.val k - state pass t k| ≤ 1 / 10 :=
    (norm_le_pi_norm (y.val-state pass t) k).trans hy
  have hx := (abs_le.mp (he (.inr (.inl i))))
  change -(1 / 10 : ℝ) ≤ mindActivity y.val i - activity t i ∧
    mindActivity y.val i - activity t i ≤ 1 / 10 at hx
  have hv (b : Fin 2) : -(1 / 10 : ℝ) ≤ mindValue y.val i b () ∧
      mindValue y.val i b () ≤ 3 / 10 := by
    have h := abs_le.mp (he (.inr (.inr (.inl (i,b,())))))
    change -(1 / 10 : ℝ) ≤ mindValue y.val i b () -
      Real.smoothTransition t * (if b=0 then (1 / 10 : ℝ) else 1 / 5) ∧
      mindValue y.val i b () - Real.smoothTransition t *
        (if b=0 then (1 / 10 : ℝ) else 1 / 5) ≤ 1 / 10 at h
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    fin_cases b <;> norm_num at h ⊢ <;> constructor <;> nlinarith [h.1,h.2]
  have hv0 := hv 0
  have hv1 := hv 1
  have hact := activity_bounds t i
  have haw : mind.reads.awarenessBar = (9 / 100 : ℝ) := by
    norm_num [mind,A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
      RationalMind.toInstance,data]
  have hat : mind.reads.attentionBar = (1 : ℝ) := by
    norm_num [mind,A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
      RationalMind.toInstance,data]
  have hac : mind.reads.actionBar = (1 : ℝ) := by
    norm_num [mind,A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
      RationalMind.toInstance,data]
  have hmask : mind.reads.outputs i = decide (i=3) := rfl
  cases c
  · simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,
      Bool.false_eq_true,ite_false,hmask,hac]
    rw [output_read]
    by_cases hi : i=3
    · have ha : activity t i=2 := by simp [activity,hi]
      subst i
      simp only [decide_true,ite_true,iff_true]
      norm_num only [epsilon]
      linarith [hx.1,hv0.1,hv1.2]
    · simp [hi]
  · simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,ite_true,haw,hat]
    rw [attention_read,le_min_iff]
    by_cases hi : i=3
    · have ha : activity t i=2 := by simp [activity,hi]
      subst i
      simp only [iff_true]
      norm_num only [epsilon]
      constructor <;> linarith [hx.1,hv0.1,hv1.2]
    · have ha : activity t i ≤ 1 / 5 := by simpa only [hi,ite_false] using hact.2
      simp only [hi,iff_false,not_and]
      intro _
      norm_num only [epsilon]
      linarith [hx.2,hv0.2,hv1.1]

end
end MindFormal.A695LearningValue.Formation
