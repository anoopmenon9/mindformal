import MindFormal.Example.GroupsTrade.Native
import MindFormal.Tools.AgreementClosure.Meetings
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! A complete native world with standing agreements and rare encounters.
Meeting randomness is read only after its Brownian increment has ended;
ownership/payment delivery also waits for the actual strict-past assents. -/

namespace MindFormal.AgreementClosure.RareNative
noncomputable section
open GroupsWorld GroupsTrade Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}

def metBefore (B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ)
    (j : ContractPresentation.Coord) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∃ k : ℕ, (k + 1 : ℝ≥0) < t ∧ ω ∈ meeting B j k

theorem metBefore_joint (hB : BrownianFiltration μ ℱ B) (j : ContractPresentation.Coord) :
    MeasurableSet {p : ℝ≥0 × Ω | metBefore B j p.1 p.2} := by
  simp only [metBefore, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((meeting_measurable hB j k).preimage measurable_snd)

theorem metBefore_progressive (hB : BrownianFiltration μ ℱ B)
    (j : ContractPresentation.Coord) (H : ℝ≥0) :
    MeasurableSet[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      {p : Iic H × Ω | metBefore B j p.1 p.2} := by
  let : MeasurableSpace Ω := ℱ H
  change MeasurableSet {p : Iic H × Ω | metBefore B j p.1 p.2}
  simp only [metBefore, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : (k + 1 : ℝ≥0) ≤ H
  · exact (measurableSet_lt measurable_const
      (measurable_subtype_coe.comp measurable_fst)).inter
        ((meeting_known (mΩ := mΩ) hB j k hk).preimage measurable_snd)
  · have he : {p : Iic H × Ω | (k + 1 : ℝ≥0) < p.1 ∧ p.2 ∈ meeting B j k} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hk (hp.1.le.trans p.1.property)
    rw [he]; exact MeasurableSet.empty

def world (hB : BrownianFiltration μ ℱ B) (j : ContractPresentation.Coord) :
    PrimitiveWorld μ ℱ (fun a : Bool ↦ (trader a).sensed) where
  emit t h ω := if metBefore B j t ω then GroupsTrade.packet false h else GroupsTrade.packet true h
  joint := by
    have hist : Measurable (fun p : ℝ≥0 × (ActionHistories Bool (fun _ ↦ 12) × Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val) := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact Measurable.ite
      ((metBefore_joint hB j).preimage (measurable_fst.prodMk measurable_snd.snd))
      ((GroupsTrade.measurable_packet false).comp hist)
      ((GroupsTrade.measurable_packet true).comp hist)
  progressive H := by
    let : MeasurableSpace Ω := ℱ H
    have hist : Measurable (fun p : Iic H × (ActionHistories Bool (fun _ ↦ 12) × Ω) ↦
        fun a ↦ actionPast p.1 (p.2.1 a).val) := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact Measurable.ite
      ((metBefore_progressive (mΩ := mΩ) hB j H).preimage
        (measurable_fst.prodMk measurable_snd.snd))
      ((GroupsTrade.measurable_packet false).comp hist)
      ((GroupsTrade.measurable_packet true).comp hist)
  common_bound := .of_forall fun _ _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ by
    split_ifs <;>
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr <;> intro a <;>
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr <;> intro i <;>
      rw [Real.norm_eq_abs, abs_of_nonneg (GroupsTrade.packet_bounds _ _ _ _).1] <;>
      exact (GroupsTrade.packet_bounds _ _ _ _).2⟩
  nonnegative := by
    intro t h ω a i
    split_ifs <;> exact (GroupsTrade.packet_bounds _ _ a i).1
  off_sensed := by
    intro t h ω a i hi
    exfalso
    exact hi (by simp [trader, ContractPresentation.mind, ContractPresentation.data,
      RationalMind.toInstance])

def group [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : ContractPresentation.Coord) :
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
  world := world hB j

end
end MindFormal.AgreementClosure.RareNative
