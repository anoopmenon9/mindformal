import MindFormal.Example.CompanionNativeSupport.ReleasePathMap
import MindFormal.Example.CompanionNativeSupport.OwnRelease
import MindFormal.Run.CompanionNativeSupport.FiniteObservation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory A695LearningValue A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal
open A617PaperConsumers.Formation (Billed billedRow)
attribute [local instance] Classical.propDecidable

abbrev Observation :=
  C(HorizonTime (horizon : ℝ), MindState (Fin 6) 2 Unit Unit) × (Bool × Fin 2 → ℝ)

/-- Bounded full-state and exact native first/second-time observation.
The state truncation is inactive on the certified original innovation tube. -/
def sourceObservation (w : CompactSources horizon Coord) : Observation :=
  (originalPathSystem.boundedState horizon w,
    fun p ↦ originalPathSystem.recordTime horizon w p.1 p.2)

theorem sourceObservation_measurable : Measurable sourceObservation :=
  (originalPathSystem.boundedState_measurable horizon).prodMk
    (measurable_pi_iff.mpr fun p ↦ originalPathSystem.recordTime_measurable horizon p.1 p.2)

theorem sourceObservation_bound (w : CompactSources horizon Coord) :
    ‖sourceObservation w‖ ≤ 5 := by
  apply max_le
  · exact originalPathSystem.boundedState_norm horizon w
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
    intro p
    have h := originalPathSystem.recordTime_bounds horizon w p.1 p.2
    change |originalPathSystem.recordTime horizon w p.1 p.2| ≤ 5
    rw [abs_of_nonneg h.1]
    exact h.2.trans (by norm_num [horizon])

theorem sourceObservation_memLp (ν : Measure (CompactSources horizon Coord))
    [IsFiniteMeasure ν] : MemLp sourceObservation 1 ν :=
  MemLp.of_bound sourceObservation_measurable.aestronglyMeasurable 5
    (.of_forall sourceObservation_bound)

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeObservation (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) : Observation :=
  (nativeCompactPath ((experiment B hB).supportHistory ω) horizon,
    fun p ↦ ((nativeActionHistory
      (((experiment B hB).supportHistory ω).native horizon p.1)).val p.2).1)

/-- Uniform bounds for every physical state coordinate on the original
good event; the signed links and values and all D4 traces are included. -/
theorem original_compact_bound (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) (hg : (experiment B hB).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
      |((experiment B hB).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius) :
    ‖nativeCompactPath ((experiment B hB).supportHistory ω) horizon‖ ≤ 5 := by
  let R := (experiment B hB).supportHistory ω
  have hs : R.state 0 = A617PaperConsumers.Formation.start.val := by
    rw [physicalGlobal_state_zero]
    rfl
  have hu : ∀ t ∈ Icc (0 : ℝ) horizon, R.input t = cue := by
    intro t _
    simp only [PhysicalGlobalData.input,R,PhysicalNoiseData.globalData,hg,ite_true]
    rfl
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro d
  rw [nativeCompactPath_eval]
  rw [Real.norm_eq_abs]
  have ht : (⟨(t : ℝ),t.property.1⟩ : ℝ≥0) = (t : ℝ).toNNReal := by
    exact Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
  rw [ht]
  change |R.state t d| ≤ 5
  rcases d with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · exact (cue_links R rfl hs hu hn t.property i j).le
  · change |R.x t i| ≤ 5
    have hzero : 0 ≤ R.x t i := (R.realPath t).property.1 i
    rw [abs_of_nonneg hzero]
    exact (cue_caps R rfl hs hn t.property i).1.trans (by norm_num)
  · cases a
    exact (cue_values R rfl hs hu hn t.property i b).trans (by norm_num)
  · cases l
    change |R.r t i ()| ≤ 5
    have hzero : 0 ≤ R.r t i () := (R.realPath t).property.2 i ()
    rw [abs_of_nonneg hzero]
    exact (cue_caps R rfl hs hn t.property i).2.trans (by norm_num)

/-- Actual full state and both matched native times agree with the bounded
measurable observation on the entire original good event, almost surely. -/
theorem observation_binding (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ,
      (experiment B hB).own.data.toPhysicalNoiseData.Good ω →
      (∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
        |((experiment B hB).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius) →
      nativeObservation B hB ω = sourceObservation
        (sourcePaths (originalBrownian B) horizon ω) := by
  filter_upwards [original_path_binding B hB,original_history_binding B hB]
    with ω hp hh hg hn
  apply Prod.ext
  · change nativeCompactPath _ _ = originalPathSystem.boundedState horizon _
    unfold FinitePathSystem.boundedState
    dsimp only
    rw [← hp,ite_eq_left (original_compact_bound B hB ω hg hn)]
  · funext p
    exact congrArg (fun h : FiniteActionHistory (Fin 6) ↦ (h.val p.2).1) (hh p.1)

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
