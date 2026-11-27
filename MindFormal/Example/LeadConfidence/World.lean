import MindFormal.Example.LeadConfidence.Primitives
import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Example.TaskPreparations.Native
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- The full-pool answer supports, with sigma one and inhibition 1/20. -/
def baseline (d : ℝ) (i : Fin 6) : ℝ :=
  if i=0 then 7/6+5*d/3 else if i=1 then 7/6-5*d/3 else 0

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- A native answer sends its label to the seen-answer port and a positive
rating prompt. This read uses only the original finite action history. -/
def returnInput (ρ : ℝ) (mark : Fin 6 ⊕ Unit) (i : Fin 6) : ℝ :=
  match mark with
  | .inr _ => 0
  | .inl j => if i=2 then ρ*(1+(j:ℝ)/6) else if i=3 then ρ else 0

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- Two distinct positive varying primary streams, plus the actual last-act
return. Neither future innovations nor an external correct key is read. -/
def input (d ρ t : ℝ) (h : FiniteActionHistory (Fin 6)) (i : Fin 6) : ℝ :=
  baseline d i + (if i=4 then ρ*(3/2+Real.sin t/2)
    else if i=5 then ρ*(3/2+Real.cos t/2) else 0) +
    returnInput ρ (TaskPreparations.pulseMark (1/2) t h) i

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
theorem baseline_bounds {d : ℝ} (hd : |d|<3/5) (i : Fin 6) :
    0 ≤ baseline d i ∧ baseline d i ≤ 3 := by
  have hh := abs_lt.mp hd
  unfold baseline
  split_ifs <;> constructor <;> linarith

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
theorem returnInput_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (mark : Fin 6 ⊕ Unit) (i : Fin 6) :
    0 ≤ returnInput ρ mark i ∧ returnInput ρ mark i ≤ 2*ρ := by
  cases mark with
  | inr _ => simp [returnInput,hρ]
  | inl j =>
    have hj : (j:ℝ)<6 := by exact_mod_cast j.isLt
    have hj0 : (0:ℝ) ≤ j := by positivity
    unfold returnInput
    split_ifs
    · exact ⟨mul_nonneg hρ (by positivity),by nlinarith [mul_nonneg hρ (show 0≤1-(j:ℝ)/6 by linarith)]⟩
    · exact ⟨hρ,by linarith⟩
    · exact ⟨le_rfl,by positivity⟩

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
theorem input_bounds {d ρ : ℝ} (hd : |d|<3/5) (hρ : 0 ≤ ρ)
    (t : ℝ) (h : FiniteActionHistory (Fin 6)) (i : Fin 6) :
    0 ≤ input d ρ t h i ∧ input d ρ t h i ≤ 3+4*ρ := by
  have hp : 0 ≤ (if i=4 then ρ*(3/2+Real.sin t/2)
      else if i=5 then ρ*(3/2+Real.cos t/2) else 0) ∧
      (if i=4 then ρ*(3/2+Real.sin t/2)
      else if i=5 then ρ*(3/2+Real.cos t/2) else 0) ≤ 2*ρ := by
    split_ifs
    · constructor
      · exact mul_nonneg hρ (by linarith [Real.neg_one_le_sin t])
      · nlinarith [mul_nonneg hρ (sub_nonneg.mpr (Real.sin_le_one t))]
    · constructor
      · exact mul_nonneg hρ (by linarith [Real.neg_one_le_cos t])
      · nlinarith [mul_nonneg hρ (sub_nonneg.mpr (Real.cos_le_one t))]
    · exact ⟨le_rfl,by positivity⟩
  have hb := baseline_bounds hd i
  have hr := returnInput_bounds hρ (TaskPreparations.pulseMark (1/2) t h) i
  dsimp only [input]
  exact ⟨by linarith,by linarith⟩

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
theorem input_measurable (d ρ : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 6) ↦ input d ρ p.1 (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.add
  · apply measurable_const.add
    split_ifs <;> fun_prop
  · exact (measurable_of_finite (fun mark ↦ returnInput ρ mark i)).comp
      ((TaskPreparations.pulseMark_measurable (1/2)).comp
        (measurable_fst.prodMk actionPast_measurable))

attribute [local irreducible] actionPast
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- Joint causality and the history-uniform input bound. -/
theorem input_causal {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    {d ρ : ℝ} (hd : |d|<3/5) (hρ : 0≤ρ) :
    CausalWorldHyp G.μ G.filtration (fun t h (_ : Ω) ↦ input d ρ t h) where
  joint := by
    change Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory (Fin 6) //
      ChronologicalHistory h}) × Ω ↦ input d ρ p.1.1 (actionPast p.1.1 p.1.2.val))
    have hp : Measurable (fun p : (ℝ≥0 ×
        {h : FiniteActionHistory (Fin 6) // ChronologicalHistory h}) × Ω ↦
        ((p.1.1 : ℝ),p.1.2.val)) := by fun_prop
    convert (input_measurable d ρ).comp hp using 1
    rfl
  history_progressive := fun H ↦ by
    let : MeasurableSpace Ω := G.filtration H
    change Measurable (fun p :
      (Iic H × {h : FiniteActionHistory (Fin 6) // ChronologicalHistory h}) × Ω ↦
      input d ρ (p.1.1 : ℝ≥0) (actionPast (p.1.1 : ℝ≥0) p.1.2.val))
    have hp : Measurable (fun p :
      (Iic H × {h : FiniteActionHistory (Fin 6) // ChronologicalHistory h}) × Ω ↦
      (((p.1.1 : ℝ≥0) : ℝ),p.1.2.val)) :=
      (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)
    convert (input_measurable d ρ).comp hp using 1
    rfl
  common_bound := by
    apply Filter.Eventually.of_forall
    intro ω h hh R hR
    refine ⟨3+4*ρ,by positivity,?_⟩
    intro t ht
    change ‖input d ρ t (actionPast t h)‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hb := input_bounds hd hρ t (actionPast t h) i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- The existing causal world, with positive auxiliary parameters. -/
def world {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5) :
    ConstructedWorld (nonlinearMind (table υ ρ) (table_admissible hυ hρ) ρ ρ 1) G where
  world := fun t h _ ↦ input d ρ t h
  causal := input_causal G hd (by exact_mod_cast hρ.le)
  nonnegative := fun _ h _ t _ i ↦
    (input_bounds hd (show 0≤(ρ:ℝ) by exact_mod_cast hρ.le) t (actionPast t h) i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

set_option maxHeartbeats 2000000 in
-- The finite causal return and source-world reductions require additional elaboration steps.
/-- The return distinguishes the two possible answers and supplies the later
rating prompt with a strictly positive input. -/
theorem returned_answer {ρ : ℝ} (hρ : 0<ρ) :
    returnInput ρ (.inl 0) 2 ≠ returnInput ρ (.inl 1) 2 ∧
      0<returnInput ρ (.inl 0) 3 ∧ 0<returnInput ρ (.inl 1) 3 := by
  norm_num [returnInput]
  constructor
  · nlinarith
  · exact hρ

end
end MindFormal.LeadConfidence
