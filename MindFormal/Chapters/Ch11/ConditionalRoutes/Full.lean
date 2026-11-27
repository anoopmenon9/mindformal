import MindFormal.Chapters.Ch11.ConditionalRoutes.Comparison
import MindFormal.Example.ConditionalRoutes.Compatibility

set_option linter.style.header false
set_option linter.style.longLine false

/-! The complete ordinary acquired-route witness. Every behavioral conclusion
is about the constructed native experiment on its original innovations. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)

/-- The actual post-answer input, still inside the original noise horizon. -/
theorem returned_input (negative task : Bool) (ω : Ω)
    (hc : PathCertificate B hB negative task ω) {t : ℝ}
    (ht : t ∈ Ioc (deadline : ℝ) horizon) :
    ((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).input t feedback =
      parameters.a/3*answerObservation answerStart deadline endorse decline
        (actionPast t (((((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).toFinite horizon).coupledHistory false).val)) := by
  rw [hc.input t ⟨by
    have hd : (0 : ℝ) ≤ deadline := deadline.coe_nonneg
    exact hd.trans ht.1.le,ht.2⟩]
  exact physical_return B negative task ht.1 _ ω

/-- P: only a completed standard original Brownian ground. E: one admitted
mind, its two finite acquired preparations, common affirmative telling and
two native query worlds. U: their native first answers/timeouts, separately
priced binary laws, and two oppositely ordered preparation populations. -/
theorem full_certificate :
    InstanceAdmission (mind parameters) ∧
    (∀ p q, literalMeaning p q negativeAntecedent = some (!p) ∧
      literalMeaning p q negativeConsequent = some (!q)) ∧
    (∀ p q task, toldConditional p q = true →
      literalMeaning p q (premise task) = some true →
      literalMeaning p q (displayedConclusion task) = some true) ∧
    (∀ negative, mask negative 1 = {ifWord} ∧ mask negative 2 = {antecedent} ∧
      mask negative 3 = {consequent}) ∧
    (∀ negative task t, t ≤ ready → ∀ hist ω,
      strictPastInput (world B negative task).world t hist ω = display negative t) ∧
    (∀ task t, 1 < t → ∀ hist ω,
      strictPastInput (world B false task).world t hist ω =
        strictPastInput (world B true task).world t hist ω) ∧
    (∀ task, queryVector task (premise task) = 1 ∧
      queryVector task (displayedConclusion task) = 1 ∧
      (task = true → queryVector task negativeWord = 1) ∧
      queryVector task endorse = 0 ∧ queryVector task decline = 0) ∧
    ((deadline : ℝ)+queryLength < horizon) ∧
    (∀ negative task, ∃ good : Set Ω, MeasurableSet good ∧
      1-1/100 ≤ B.μ.real good ∧ ∀ ω ∈ good,
        PathCertificate B hB negative task ω ∧
        (if negative = task then
          FirstWindowAnswer (experimentWorld parameters B hB horizon (world B negative task))
            horizon ready deadline endorse ω
        else ∀ k t i, t ∈ Icc (ready : ℝ) deadline →
          (experimentWorld parameters B hB horizon (world B negative task)).supportRecord horizon false k ω ≠ (t,Sum.inl i)) ∧
        (∀ t ∈ Ioc (deadline : ℝ) horizon,
          ((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).input t feedback =
            parameters.a/3*answerObservation answerStart deadline endorse decline
              (actionPast t (((((experimentWorld parameters B hB horizon (world B negative task)).supportHistory ω).toFinite horizon).coupledHistory false).val)))) ∧
    (∀ forward task, |probability B hB forward task-referenceAnswer forward task| ≤ 1/100) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      |populationGap θ (probability B hB)-(2*θ-1)| ≤ 1/50) ∧
    0 < populationGap (3/4) (probability B hB) ∧
      populationGap (1/4) (probability B hB) < 0 := by
  refine ⟨admission parameters,negative_meanings,interpreted_inferences,
    affirmative_telling,?_,?_,query_contents,return_horizon,?_,
    response_errors B hB,(population_comparison B hB).1,(population_comparison B hB).2⟩
  · intro negative task t ht hist ω
    exact common_preparation B negative task ht hist ω
  · intro task t ht hist ω
    exact common_later_world B task ht hist ω
  · intro negative task
    obtain ⟨good,hm,hp,hc⟩ := native_patterns B hB negative task
    refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
    exact ⟨(hc ω hω).1,(hc ω hω).2,
      fun t ht ↦ returned_input B hB negative task ω (hc ω hω).1 ht⟩

end
end MindFormal.ConditionalRoutes.Acquired
