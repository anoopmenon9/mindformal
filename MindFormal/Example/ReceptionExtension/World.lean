import MindFormal.Example.ReceptionExtension.Experiment
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The supplied history has already been restricted to strict past. -/
def recent (h t : ℝ) (hist : FiniteActionHistory (Fin 2)) : Prop :=
  ∃ k i, (hist.val k).2=Sum.inl i ∧ t<(hist.val k).1+2*h

/-- On chronological received histories, the last occupied index is
exactly the most recent strictly past act. Label 1 is the source's label 1. -/
def lastOne (hist : FiniteActionHistory (Fin 2)) : Prop :=
  ∃ k, (hist.val k).2=Sum.inl 1 ∧
    ∀ l, k<l → (hist.val l).2=Sum.inr ()

theorem recent_measurable (h : ℝ) :
    MeasurableSet {p : ℝ × FiniteActionHistory (Fin 2) | recent h p.1 p.2} := by
  simp only [recent,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro i
  have hs : Measurable (fun p : ℝ × FiniteActionHistory (Fin 2) ↦ p.2.val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurableSet_eq_fun hs.snd measurable_const).inter
    (measurableSet_lt measurable_fst (hs.fst.add_const (2*h)))

theorem lastOne_measurable : MeasurableSet {hist | lastOne hist} := by
  have hs (l : ℕ) : Measurable (fun hist : FiniteActionHistory (Fin 2) ↦ hist.val l) :=
    (measurable_pi_apply l).comp measurable_subtype_coe
  simp only [lastOne,ofPred_exists,ofPred_and]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun
      (((measurable_pi_apply k).comp measurable_subtype_coe).snd) measurable_const
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    by_cases hk : k<l
    · simp only [hk]
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_eq_fun (hs l).snd measurable_const
    · simp [hk]

/-- RV1's exact calendar and two action-dependent returns. Content zero
is the source priority label two; content one receives the new input. -/
def returnedInput (h t : ℝ) (hist : FiniteActionHistory (Fin 2)) (i : Fin 2) : ℝ :=
  (if i=0 then 1 else if t<h then 1 else 12/5)+
    (if recent h t hist then 1 else 0)/10+
    (if i=0 then 0 else (if lastOne hist then 1 else 0)/20)

theorem returned_bounds (h t : ℝ) (hist : FiniteActionHistory (Fin 2)) :
    0 ≤ returnedInput h t hist ∧ ‖returnedInput h t hist‖ ≤ 3 := by
  constructor
  · intro i
    unfold returnedInput
    split_ifs <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro i
    unfold returnedInput
    split_ifs <;> norm_num

theorem returned_measurable (h : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 2) ↦ returnedInput h p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  unfold returnedInput
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin 2) ↦
      if recent h p.1 p.2 then (1:ℝ) else 0) :=
    measurable_const.ite (recent_measurable h) measurable_const
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 2) ↦
      if lastOne p.2 then (1:ℝ) else 0) :=
    (measurable_const.ite lastOne_measurable measurable_const).comp measurable_snd
  by_cases hi : i=0
  · simp only [hi,ite_true,add_zero]
    exact measurable_const.add (hp.div_const 10)
  · simp only [hi,ite_false]
    exact ((measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const).add (hp.div_const 10)).add (hl.div_const 20)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exact causal source protocol in the existing world interface.
All input bounds are proved uniformly on chronological native histories. -/
def newWorld (ε h : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind 0 ε h) G where
  world := fun t hist _ ↦ returnedInput h t hist
  causal := {
    joint := by
      exact (returned_measurable h).comp
        ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := by
      intro T
      exact (returned_measurable h).comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨3,by norm_num,fun _ _ ↦ (returned_bounds _ _ _).2⟩ }
  nonnegative := fun _ _ _ _ _ ↦ (returned_bounds _ _ _).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    simp [mind,data,RationalMind.toInstance] at hi

end
end MindFormal.ReceptionExtension
