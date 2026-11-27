import MindFormal.Example.PegAttempt.Preparation
import MindFormal.Example.PegAttempt.Instance
import MindFormal.Example.LearningReferenceBuilder
import MindFormal.Run.LearningContraction

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The complete deterministic training reference uses the actual constant
preparation input, including its arrangement observation. The rational
certificate encloses all relation, activity, value and trace coordinates. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def teaching : Fin 3 → ℝ := fun i ↦
  (if i = 0 then 10 else if i = 1 then 10 else 1/10000) +
    if i = 2 then (1/1000000000000)*returnObservation (initial,false) else 0

theorem teaching_nonnegative : 0 ≤ teaching := by
  intro i
  have h := (returnObservation_bounds (initial,false)).1
  unfold teaching
  split_ifs <;> positivity

def trainingHorizon : ℝ≥0 := ⟨1/10,by norm_num⟩

theorem training_regular : PhysicalCoefficientRegularity mind.drift :=
  pegPreparationRational.physicalRegular pegPreparationRational_admissible

def trainingReference : LearningReference mind.drift trainingHorizon :=
  learningReferenceFromInput mind.drift training_regular
    (fun _ ↦ by norm_num [mind,pegPreparationRational,RationalMind.toInstance,
      EquationInstance.drift]) trainingHorizon (ContinuousMap.const ℝ teaching)
    (fun _ _ ↦ teaching_nonnegative) start

theorem schedule_length : pegPreparationRational.schedule.length = 4 := rfl

theorem schedule_end : pegPreparationRational.breaks 4 = (1/10 : ℚ) := by decide +kernel

theorem schedule_inputs : ∀ k < 4, ∀ i : Fin 3,
    (pegPreparationRational.pieceAt k).input i =
      [if i = 0 then 10 else if i = 1 then 10 else 1/10000] := by decide +kernel

theorem schedule_focus : ∀ k < 4, ∀ i : Fin 3,
    (pegPreparationRational.pieceAt k).focus i = 0 := by decide +kernel

theorem training_certified :
    pegPreparationRational.ContractionCertified pegPreparationCertificate trainingReference := by
  refine ⟨pegPreparationRational_admissible,pegPreparationCertificate_check,
    training_regular,pegPreparationRational.represents_drift pegPreparationRational_admissible,
    ?_,fun _ ↦ rfl,?_,?_,?_⟩
  · rw [schedule_length,schedule_end]
    change ((1/10 : ℚ) : ℝ) ≤ (1/10 : ℝ)
    norm_num
  · intro k hk t _ i
    change |teaching i - reval ((pegPreparationRational.pieceAt k).input i)
      (t-pegPreparationRational.breaks k)| ≤ (pegPreparationCertificate.η : ℝ)
    rw [schedule_inputs k (by simpa [schedule_length] using hk)]
    have h := returnObservation_bounds (initial,false)
    fin_cases i <;> norm_num [teaching,reval,pegPreparationCertificate,
      abs_of_nonneg h.1]; nlinarith
  · intro k _
    exact continuous_const.continuousOn
  · intro k hk t _ i
    change (0 : ℝ) = ((pegPreparationRational.pieceAt k).focus i : ℝ)
    rw [schedule_focus k (by simpa [schedule_length] using hk)]
    norm_num

theorem reference_bound : ∀ t, ‖trainingReference.path t‖ ≤ 1 := by
  intro t
  have htime : 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1/10 := t.property
  have h := pegPreparationRational.contraction_certificate_margins training_certified
  have hk : ∃ k < 4, (t : ℝ) ∈ Icc (pegPreparationRational.breaks k : ℝ)
      (pegPreparationRational.breaks (k+1)) := by
    by_cases he : (t : ℝ) = 1/10
    · refine ⟨3,by norm_num,?_⟩
      rw [schedule_end]
      have h3 : pegPreparationRational.breaks 3 = (3/40 : ℚ) := by decide +kernel
      rw [h3,he]
      norm_num
    · obtain ⟨k,hk,ht⟩ := pegPreparationRational.exists_piece_Ico
        (t := (t : ℝ)) (by
          rw [schedule_length,schedule_end]
          exact ⟨htime.1,by norm_num; exact lt_of_le_of_ne htime.2 he⟩)
      exact ⟨k,by simpa [schedule_length] using hk,ht.1,ht.2.le⟩
  obtain ⟨k,hk,ht⟩ := hk
  have hn := (h k (by simpa [schedule_length] using hk)).2.1 t ht
  simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val] at hn
  exact hn.trans (by
    have hq : ∀ j < 4, pegPreparationRational.wnormAt pegPreparationCertificate j ≤ 1 := by
      decide +kernel
    exact_mod_cast hq k hk)

theorem reference_acquired : (1/100000 : ℝ) ≤
    mindRelation (trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) 1 0 := by
  have h := (pegPreparationRational.contraction_certificate_margins training_certified
    3 (by decide)).2.2 (.inl (1,0))
  rw [show pegPreparationRational.breaks (3+1) = (1/10 : ℚ) from schedule_end] at h
  have hq : (1/100000 : ℚ) + (pegPreparationCertificate.at 3).ρ /
      pegPreparationCertificate.weight (.inl (1,0)) ≤
      qeval ((pegPreparationCertificate.at 3).path (.inl (1,0)))
        (pegPreparationRational.pieceAt 3).dur := by decide +kernel
  have hr : (1/100000 : ℝ) + ((pegPreparationCertificate.at 3).ρ : ℝ) /
      pegPreparationCertificate.weight (.inl (1,0)) ≤
      (qeval ((pegPreparationCertificate.at 3).path (.inl (1,0)))
        (pegPreparationRational.pieceAt 3).dur : ℝ) := by
    have hh : (((1/100000 : ℚ) + (pegPreparationCertificate.at 3).ρ /
        pegPreparationCertificate.weight (.inl (1,0)) : ℚ) : ℝ) ≤
        (qeval ((pegPreparationCertificate.at 3).path (.inl (1,0)))
          (pegPreparationRational.pieceAt 3).dur : ℝ) := by exact_mod_cast hq
    push_cast at hh
    exact hh
  simp only [ContinuousMap.coe_IccExtend] at h
  rw [show ((1/10 : ℚ) : ℝ) = (1/10 : ℝ) by norm_num] at h
  rw [IccExtend_of_mem trainingHorizon.coe_nonneg _
    (show (1/10 : ℝ) ∈ Icc 0 (trainingHorizon : ℝ) from ⟨by norm_num,le_rfl⟩)] at h
  change |mindRelation (trainingReference.path _) 1 0 - _| ≤ _ at h
  linarith [(abs_le.mp h).1]

end
end MindFormal.PegAttempt
