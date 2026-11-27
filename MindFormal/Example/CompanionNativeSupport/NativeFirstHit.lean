import MindFormal.Example.CompanionNativeSupport.AuxiliaryScores
import MindFormal.Example.CompanionNativeSupport.ReleaseObservation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory A695LearningValue A773ChangeOfMeasure A699Shared
open AccessibleOutcome A705SupportPrograms
open scoped NNReal ENNReal

def firstTime (R : PhysicalGlobalData 6 2 Unit Unit) (race : Bool) : ℝ :=
  ((nativeActionHistory (R.native horizon race)).val 0).1

theorem original_read_guard (R : PhysicalGlobalData 6 2 Unit Unit)
    (hr : R.reads = (Shared.mind Shared.amplitude).reads) (race : Bool)
    (t : HorizonTime (horizon : ℝ)) :
    R.reads.guards race (R.realPath t) 2 =
      readCPath race (nativeCompactPath R horizon) t-raceBar race := by
  have ht : (⟨(t : ℝ),t.property.1⟩ : ℝ≥0) = (t : ℝ).toNNReal :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
  cases race
  · rw [Shared.action_guard R hr]
    norm_num only [Fin.reduceFinMk,Fin.isValue,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceLT,ite_true]
    simp only [readCPath,readC,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,
      nativeCompactPath_eval,ht,raceBar,noisyIndex,activityRow,valueRow]
    rfl
  · rw [focus_guard R hr]
    simp only [readCPath,readC,ContinuousMap.coe_mk,ite_true,nativeCompactPath_eval,ht,
      raceBar,noisyIndex,activityRow]
    rfl

theorem original_first_hit (R : PhysicalGlobalData 6 2 Unit Unit)
    (hr : R.reads = (Shared.mind Shared.amplitude).reads) (race : Bool) (t : ℝ)
    (he : ((R.native horizon race).search 0).event = some (t, 2)) :
    compactFirstHit horizon.coe_nonneg (raceBar race)
      (readCPath race (nativeCompactPath R horizon)) = (t.toNNReal : ℝ≥0∞) :=
  native_first_hit horizon (R.native horizon race) he _ _ (original_read_guard R hr race)

theorem firstTime_of_event (R : PhysicalGlobalData 6 2 Unit Unit) (race : Bool)
    (t : ℝ) (he : ((R.native horizon race).search 0).event = some (t, 2)) :
    firstTime R race = t := by simp [firstTime,nativeActionHistory,he]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem removal_first_hit (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) (race : Bool) (t : ℝ)
    (he : ((((experiment B hB).supportHistory ω).native horizon race).search 0).event =
      some (t, 2)) (w : CompactSources horizon NoiseRows)
    (hw : nativeCompactPath ((experiment B hB).supportHistory ω) horizon =
      physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w)) :
    compactFirstHit horizon.coe_nonneg (raceBar race) (auxScore race w) =
      (t.toNNReal : ℝ≥0∞) := by
  have hh := original_first_hit ((experiment B hB).supportHistory ω) rfl race t he
  rw [hw,original_aux_score] at hh
  exact hh

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
