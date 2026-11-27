import MindFormal.Example.A695LearningValue.ValuePrimitives
import MindFormal.Run.GroupsWorld.PrimitiveWorld
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RawHist := Fin 2 → FiniteActionHistory (Fin 4)

def delay (a : Fin 2) : ℝ := if a = 0 then 0 else 1 / 20

def pulse (d t : ℝ) : ℝ := (Icc d (d + 1 / 4)).indicator (fun _ ↦ 1) t

theorem pulse_bounds (d t : ℝ) : pulse d t ∈ Icc (0 : ℝ) 1 := by
  unfold pulse
  by_cases ht : t ∈ Icc d (d + 1 / 4)
  · rw [Set.indicator_of_mem ht]
    norm_num
  · rw [Set.indicator_of_notMem ht]
    norm_num

theorem pulse_measurable (d : ℝ) : Measurable (pulse d) :=
  measurable_const.indicator measurableSet_Icc

theorem pulse_integrable (d H : ℝ) : IntervalIntegrable (pulse d) volume 0 H :=
  ⟨(intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 H).1.indicator measurableSet_Icc,
   (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 H).2.indicator measurableSet_Icc⟩

/-- Primary deliveries depend only on the arm's delay. Nonprimary
receipts respond to the first actual, strict-past native action. -/
def word (t : ℝ≥0) (h : RawHist) (a : Fin 2) : Fin 4 → ℝ :=
  ![if ((h a).val 0).2 = .inl 0 then 2 else 1,
    if ((h a).val 0).2 = .inl 1 then 2 else 1,
    pulse (delay a) t, pulse (delay a) t]

theorem word_bounds (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 4) :
    word t h a i ∈ Icc (0 : ℝ) 2 := by
  have hp := pulse_bounds (delay a) t
  fin_cases i
  · change (if ((h a).val 0).2 = .inl 0 then (2 : ℝ) else 1) ∈ Icc 0 2
    split_ifs <;> norm_num
  · change (if ((h a).val 0).2 = .inl 1 then (2 : ℝ) else 1) ∈ Icc 0 2
    split_ifs <;> norm_num
  · exact ⟨hp.1, hp.2.trans (by norm_num)⟩
  · exact ⟨hp.1, hp.2.trans (by norm_num)⟩

theorem first_measurable (a : Fin 2) : Measurable (fun h : RawHist ↦ ((h a).val 0).2) :=
  ((measurable_pi_apply 0).comp
    (measurable_subtype_coe.comp (measurable_pi_apply a))).snd

theorem word_measurable : Measurable (fun p : ℝ≥0 × RawHist ↦ word p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact Measurable.ite
      (measurableSet_eq_fun ((first_measurable a).comp measurable_snd) measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite
      (measurableSet_eq_fun ((first_measurable a).comp measurable_snd) measurable_const)
      measurable_const measurable_const
  · exact (pulse_measurable (delay a)).comp (measurable_coe_nnreal_real.comp measurable_fst)
  · exact (pulse_measurable (delay a)).comp (measurable_coe_nnreal_real.comp measurable_fst)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

def world : PrimitiveWorld μ ℱ (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 4))) where
  emit := fun t h _ ↦ word t h
  joint := by
    let past : ℝ≥0 × (ActionHistories (Fin 2) (fun _ ↦ 4) × Ω) → RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact word_measurable.comp (measurable_fst.prodMk hp)
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    let past : Iic H × (ActionHistories (Fin 2) (fun _ ↦ 4) × Ω) → RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact word_measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨2, by norm_num, fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (word_bounds t _ a i).1]
    exact (word_bounds t _ a i).2⟩
  nonnegative := fun t _ _ a i ↦ (word_bounds t _ a i).1
  off_sensed := fun _ _ _ _ _ hi ↦ by simp at hi

end
end MindFormal.A695LearningValue.ValueDelay
