import MindFormal.Example.A695LearningValue.ConceptPrimitives
import MindFormal.Example.A695LearningValue.ValueWorld

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RawHist := ValueDelay.RawHist

/-- Both primary kinds pulse and then have a neither-delivery interval.
The next nonprimary slot uses the preceding actual emitted act. The local
comparison ends strictly before that next slot. -/
def word (side : Fin 2) (t : ℝ≥0) (h : RawHist) (a : Fin 2) : Fin 4 → ℝ :=
  ![if (t : ℝ) < 1 / 2 then initialInput side 0
      else if ((h a).val 0).2 = .inl 0 then 2 else 1,
    if (t : ℝ) < 1 / 2 then 0
      else if ((h a).val 0).2 = .inl 1 then 2 else 1,
    ValueDelay.pulse 0 t, ValueDelay.pulse 0 t]

theorem word_bounds (side : Fin 2) (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 4) :
    word side t h a i ∈ Icc (0 : ℝ) 3 := by
  have hp := ValueDelay.pulse_bounds 0 t
  fin_cases i
  · change (if (t : ℝ) < 1 / 2 then initialInput side 0 else _) ∈ Icc 0 3
    split_ifs <;> fin_cases side <;> norm_num [initialInput]
  · change (if (t : ℝ) < 1 / 2 then (0 : ℝ) else _) ∈ Icc 0 3
    split_ifs <;> norm_num
  · exact ⟨hp.1, hp.2.trans (by norm_num)⟩
  · exact ⟨hp.1, hp.2.trans (by norm_num)⟩

theorem word_measurable (side : Fin 2) : Measurable (fun p : ℝ≥0 × RawHist ↦ word side p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  have ht : MeasurableSet {p : ℝ≥0 × RawHist | (p.1 : ℝ) < 1 / 2} :=
    measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst)
    (measurable_const (a := (1 / 2 : ℝ)))
  fin_cases i
  · exact Measurable.ite ht measurable_const (Measurable.ite
      (measurableSet_eq_fun ((ValueDelay.first_measurable a).comp measurable_snd) measurable_const)
      measurable_const measurable_const)
  · exact Measurable.ite ht measurable_const (Measurable.ite
      (measurableSet_eq_fun ((ValueDelay.first_measurable a).comp measurable_snd) measurable_const)
      measurable_const measurable_const)
  · exact (ValueDelay.pulse_measurable 0).comp (measurable_coe_nnreal_real.comp measurable_fst)
  · exact (ValueDelay.pulse_measurable 0).comp (measurable_coe_nnreal_real.comp measurable_fst)

theorem word_initial (side : Fin 2) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 8)
    (h : RawHist) (a : Fin 2) : word side t h a = initialInput side := by
  have hslot : (t : ℝ) < 1 / 2 := by linarith
  have hp : (t : ℝ) ∈ Icc 0 (0 + 1 / 4) := ⟨t.coe_nonneg, by linarith⟩
  funext i
  fin_cases i
  · change (if (t : ℝ) < 1 / 2 then initialInput side 0 else _) = initialInput side 0
    rw [ite_eq_left hslot]
  · change (if (t : ℝ) < 1 / 2 then (0 : ℝ) else _) = 0
    rw [ite_eq_left hslot]
  · change ValueDelay.pulse 0 t = 1
    exact Set.indicator_of_mem hp _
  · change ValueDelay.pulse 0 t = 1
    exact Set.indicator_of_mem hp _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

def world (side : Fin 2) : PrimitiveWorld μ ℱ
    (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 4))) where
  emit := fun t h _ ↦ word side t h
  joint := by
    let past : ℝ≥0 × (ActionHistories (Fin 2) (fun _ ↦ 4) × Ω) → RawHist :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact (word_measurable side).comp (measurable_fst.prodMk hp)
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
    exact (word_measurable side).comp ((measurable_subtype_coe.comp measurable_fst).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨3, by norm_num, fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (word_bounds side t _ a i).1]
    exact (word_bounds side t _ a i).2⟩
  nonnegative := fun t _ _ a i ↦ (word_bounds side t _ a i).1
  off_sensed := fun _ _ _ _ _ hi ↦ by simp at hi

end
end MindFormal.A695LearningValue.Concept
