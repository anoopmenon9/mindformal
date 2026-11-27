import MindFormal.Example.CompanionNativeSupport.ReleaseRemoval
import MindFormal.Run.CompanionNativeSupport.AuxiliaryCoordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem pairControl_first (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) (t : ℝ≥0) (ω : Ω)
    (j : NoiseRows) :
    pairControl G hG c t ω (true,noisyIndex j) =
      -singleControl (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter) t ω j := by
  rcases j with ij | (i | iba) <;> rfl

theorem pairControl_coupled (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) (hc : couplingSine c ≠ 0)
    (t : ℝ≥0) (ω : Ω) (j : NoiseRows) :
    c.val * pairControl G hG c t ω (true,noisyIndex j) +
        couplingSine c * pairControl G hG c t ω (false,noisyIndex j) =
      -singleControl (coupledGround G c) (coupledGround_completed G hG c) t ω j := by
  rcases j with ij | (i | iba)
  all_goals
    simp only [pairControl,pairControlMap,Bool.false_eq_true,ite_true,
      ite_false,noisyIndex,noisyInclusion,ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
    field_simp [hc]
    ring

theorem identical_sources (G : EquationGround Ω (Bool × Coord)) (j : Coord)
    (t : ℝ≥0) (ω : Ω) :
    (coupledGround G identicalParameter).brownian j t ω = G.brownian (true,j) t ω := by
  rw [coupledGround_sources]
  simp [identicalParameter,couplingSine]

/-- Native drift removal on the original good tube. No path, success or
native record is assumed; only the constructed corrected-source identity is
passed from the equivalent-measure theorem. -/
theorem single_native_removal (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) (hg : (experiment B hB).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : A617PaperConsumers.Formation.Billed,
      |((experiment B hB).supportHistory ω).driver t.toNNReal
        (A617PaperConsumers.Formation.billedRow d)| ≤ radius)
    (hb : ∀ j : NoiseRows, B.brownian (noisyIndex j) 0 ω = 0)
    (hd : ∀ t ≤ horizon, ((experiment B hB).supportHistory ω).driver t =
      fullLoading originalLoading (fun j ↦ B.brownian (noisyIndex j) t ω))
    (w : CompactSources horizon NoiseRows)
    (hw : ∀ j t, w j t = B.brownian (noisyIndex j) t ω -
      ∫ s in Ioc 0 (t : ℝ≥0), -singleControl B hB s ω j ∂timeMeasure)
    (hi : IntervalIntegrable (fun s : ℝ ↦ singleControl B hB s.toNNReal ω)
      volume 0 (horizon : ℝ)) :
    (((experiment B hB).supportHistory ω).toFinite horizon).coupledHistory =
        ((auxiliarySystem originalNoisySystem).finite horizon w).coupledHistory ∧
      nativeCompactPath ((experiment B hB).supportHistory ω) horizon =
        physicalPathValue ((auxiliarySystem originalNoisySystem).path horizon w) := by
  apply global_remove_trade ((experiment B hB).supportHistory ω) originalNoisySystem horizon
    originalLoading 600 5 (fun _ ↦ cue) rfl rfl rfl rfl (fun _ _ _ ↦ rfl) ?_ ?_
    original_noisy_loading (fun j t ↦ B.brownian (noisyIndex j) t ω) hb hd w hw hi
    (original_compact_bound B hB ω hg hn)
  · intro t _ h
    change (if (experiment B hB).own.data.toPhysicalNoiseData.Good ω then cue else 0) = cue
    rw [ite_eq_left hg]
  · intro _ _
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 600)).mpr
    intro i
    simp only [cue,Real.norm_eq_abs]
    split_ifs <;> norm_num

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
