import MindFormal.Example.GroupsTrade.Data
import MindFormal.Run.GroupsWorld.GroupGlobal
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A strictly causal one-good receipt program. Both ownership arms
retain the native assent marks, including the invalid nonowner assent.
Primary receipts include the actual payment/good and the act cost. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Histories := (a : Bool) → FiniteActionHistory (Fin 12)

def assent (h : Histories) (a : Bool) : Prop :=
  ((h a).val 0).2 = Sum.inl 0

def packet (initialTarget : Bool) (h : Histories) (a : Bool) (i : Fin 12) : ℝ :=
  if i = 2 then 1/4 else
  if i = 10 then
    if initialTarget = false ∧ assent h false ∧ assent h true then
      if a then 2/5 else 1/4 else 0
  else if i = 11 then if assent h a then 1/1000 else 0 else 0

theorem measurable_assent (a : Bool) : MeasurableSet {h : Histories | assent h a} := by
  exact (show Measurable (fun h : Histories ↦ ((h a).val 0).2) from
    ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_pi_apply a))).snd) (measurableSet_singleton _)

theorem measurable_packet (initialTarget : Bool) : Measurable (packet initialTarget) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  by_cases h2 : i = 2
  · simp only [packet, h2, ite_true]; exact measurable_const
  by_cases h10 : i = 10
  · simp only [packet, h10, show ¬ (10 : Fin 12) = 2 by decide, ite_false, ite_true]
    exact Measurable.ite ((MeasurableSet.const (initialTarget = false)).inter
      ((measurable_assent false).inter (measurable_assent true)))
      measurable_const measurable_const
  by_cases h11 : i = 11
  · simp only [packet, h11, show ¬ (11 : Fin 12) = 2 by decide,
      show ¬ (11 : Fin 12) = 10 by decide, ite_false, ite_true]
    exact Measurable.ite (measurable_assent a) measurable_const measurable_const
  · simp only [packet, h2, h10, h11, ite_false]; exact measurable_const

theorem packet_bounds (initialTarget : Bool) (h : Histories) (a : Bool) (i : Fin 12) :
    0 ≤ packet initialTarget h a i ∧ packet initialTarget h a i ≤ 1 := by
  unfold packet
  split_ifs <;> norm_num

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

def world (initialTarget : Bool) :
    PrimitiveWorld μ ℱ (fun a : Bool ↦ (trader a).sensed) where
  emit := fun _ h _ ↦ packet initialTarget h
  joint := by
    apply (measurable_packet initialTarget).comp
    apply Measurable.of_eval
    intro a
    exact actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    change Measurable (fun p : Iic t × (ActionHistories Bool (fun _ ↦ 12) × Ω) ↦
      packet initialTarget (fun a ↦ actionPast p.1 (p.2.1 a).val))
    apply (measurable_packet initialTarget).comp
    apply Measurable.of_eval
    intro a
    exact actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
  common_bound := .of_forall fun _ _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (packet_bounds _ _ _ _).1]
    exact (packet_bounds _ _ _ _).2⟩
  nonnegative := fun _ _ _ a i ↦ (packet_bounds _ _ a i).1
  off_sensed := by
    intro t h ω a i hi
    exfalso
    exact hi (by simp [trader, ContractPresentation.mind, ContractPresentation.data,
      RationalMind.toInstance])

def group [IsProbabilityMeasure μ] (initialTarget : Bool) :
    PrimitiveGroup μ ℱ Bool (fun _ ↦ 12) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      ContractPresentation.Coord where
  member := trader
  admission := admission
  start := fun a _ ↦ (prepared a).val
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun a ↦ .of_forall fun _ ↦ (prepared a).property
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := world initialTarget

end
end MindFormal.GroupsTrade
