import MindFormal.Example.CompanionNativeSupport.AuxiliaryScores
import MindFormal.Example.CompanionNativeSupport.CorrectedMarginals
import MindFormal.Tools.CompanionNativeSupport.ConditionalHit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A773ChangeOfMeasure A699Shared
open AccessibleOutcome A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def privateValue : Bool × Coord := (false,noisyIndex (valueRow 0))
abbrev OtherPaths := OtherSources privateValue → C(Icc (0 : ℝ≥0) horizon, ℝ)

def complementPaths (w : SourcePathBank horizon (Bool × Coord)) : OtherPaths :=
  fun j ↦ w j.val

def fillComplement (w : OtherPaths) : SourcePathBank horizon (Bool × Coord) :=
  fun j ↦ if hj : j=privateValue then 0 else w ⟨j,hj⟩

def withoutPrivate (w : SourcePathBank horizon (Bool × Coord)) :
    SourcePathBank horizon (Bool × Coord) :=
  fillComplement (complementPaths w)

theorem complementPaths_measurable : Measurable complementPaths :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

theorem fillComplement_measurable : Measurable fillComplement := by
  apply measurable_pi_iff.mpr
  intro j
  unfold fillComplement
  split_ifs <;> fun_prop

theorem loaded_add_smul (v w : C(Icc (0 : ℝ≥0) horizon, ℝ)) (s : ℝ) :
    loadedCompactPath Shared.amplitude horizon (v+s • w) =
      loadedCompactPath Shared.amplitude horizon v +
        loadedCompactPath (Shared.amplitude*s) horizon w := by
  ext t
  simp only [loadedCompactPath,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  ring

/-- The private second-bank positive-value source affects only the
second copy's action score, with its exact nonzero coefficient. -/
theorem aux_action_private (c : CouplingParameter)
    (w : SourcePathBank horizon (Bool × Coord)) :
    auxScore false (coupledNoisyPaths c w) =
      auxScore false (coupledNoisyPaths c (withoutPrivate w)) +
        loadedCompactPath (Shared.amplitude*couplingSine c) horizon (w privateValue) := by
  have ha : coupledNoisyPaths c w activityRow =
      coupledNoisyPaths c (withoutPrivate w) activityRow := by
    simp [coupledNoisyPaths,withoutPrivate,fillComplement,complementPaths,privateValue,
      activityRow,valueRow,noisyIndex]
  have hm : coupledNoisyPaths c w (valueRow 1) =
      coupledNoisyPaths c (withoutPrivate w) (valueRow 1) := by
    simp [coupledNoisyPaths,withoutPrivate,fillComplement,complementPaths,privateValue,
      valueRow,noisyIndex]
  have hp : coupledNoisyPaths c w (valueRow 0) =
      coupledNoisyPaths c (withoutPrivate w) (valueRow 0) +
        couplingSine c • w privateValue := by
    simp [coupledNoisyPaths,withoutPrivate,fillComplement,complementPaths,privateValue,
      valueRow,noisyIndex]
  simp only [auxScore,Bool.false_eq_true,ite_false,auxActivity]
  rw [ha,hm,hp,loaded_add_smul]
  abel

theorem aux_action_first_private (w : SourcePathBank horizon (Bool × Coord)) :
    auxScore false (coupledNoisyPaths identicalParameter w) =
      auxScore false (coupledNoisyPaths identicalParameter (withoutPrivate w)) := by
  have hh := aux_action_private identicalParameter w
  have hs : couplingSine identicalParameter = 0 := by
    norm_num [couplingSine,identicalParameter]
  have hz : loadedCompactPath (Shared.amplitude * couplingSine identicalParameter)
      horizon (w privateValue) = 0 := by
    ext t
    simp [loadedCompactPath,hs]
  simpa only [hz,add_zero] using hh

theorem auxScore_initial (w : CompactSources horizon NoiseRows) (c : Bool) :
    auxScore c w ⟨0,le_rfl,horizon.coe_nonneg⟩ = 0 := by
  have hx : auxActivity w ⟨0,le_rfl,horizon.coe_nonneg⟩ = 0 :=
    movingScalar_initial horizon.coe_nonneg 100 (fun _ ↦ 0) intervalIntegrable_const
      le_rfl _
  cases c <;> simp [auxScore,hx,loadedCompactPath_zero_at]

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
