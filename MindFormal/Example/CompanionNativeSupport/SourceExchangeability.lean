import MindFormal.Example.CompanionNativeSupport.NativeFirstHit
import MindFormal.Tools.CompanionNativeSupport.SourceReflection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A699Shared A705SupportPrograms
open AccessibleOutcome DeterministicBrownianShift.Joint
open scoped NNReal

def marginalPaths (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) :
    CompactSources horizon Coord := fun j ↦ c.val • w (true,j)+couplingSine c • w (false,j)

theorem marginalPaths_continuous (c : CouplingParameter) : Continuous (marginalPaths c) := by
  apply continuous_pi
  intro j
  unfold marginalPaths
  fun_prop

theorem marginal_identical (w : SourcePathBank horizon (Bool × Coord)) :
    marginalPaths identicalParameter w = fun j ↦ w (true,j) := by
  funext j
  simp [marginalPaths,identicalParameter,couplingSine]

def swapPaths (c : CouplingParameter) :=
  rowPathMap horizon (reflectionRow c.val (couplingSine c) (K := Coord))

theorem swap_eval (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord))
    (i : Bool × Coord) (t : Icc (0 : ℝ≥0) horizon) :
    swapPaths c w i t = if i.1 then c.val*w (true,i.2) t+couplingSine c*w (false,i.2) t
      else couplingSine c*w (true,i.2) t-c.val*w (false,i.2) t := by
  simp only [swapPaths,rowPathMap,ContinuousMap.coe_mk,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  exact reflection_linear (c := c.val) (s := couplingSine c) (fun j ↦ w j t) i

theorem swap_first (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) :
    marginalPaths identicalParameter (swapPaths c w) = marginalPaths c w := by
  rw [marginal_identical]
  funext j
  ext t
  simp only [swap_eval,ite_true,marginalPaths,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul]

theorem swap_second (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) :
    marginalPaths c (swapPaths c w) = marginalPaths identicalParameter w := by
  rw [marginal_identical]
  funext j
  ext t
  simp only [marginalPaths,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    swap_eval,Bool.false_eq_true,ite_true,ite_false]
  calc
    _ = (c.val^2+couplingSine c^2)*w (true,j) t := by ring
    _ = _ := by rw [coupling_circle]; ring

def singleTube (w : CompactSources horizon Coord) : Prop :=
  ∀ j : NoiseRows, ‖loadedCompactPath Shared.amplitude horizon (w (noisyIndex j))‖ ≤ radius

def pairedTube (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) : Prop :=
  singleTube (marginalPaths identicalParameter w) ∧ singleTube (marginalPaths c w)

theorem singleTube_measurable : MeasurableSet {w | singleTube w} := by
  unfold singleTube
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_le
    (((loadedCompactPath_measurable Shared.amplitude horizon).comp
      (measurable_pi_apply (noisyIndex j))).norm) measurable_const

theorem pairedTube_measurable (c : CouplingParameter) : MeasurableSet {w | pairedTube c w} :=
  (singleTube_measurable.preimage (marginalPaths_continuous identicalParameter).measurable).inter
    (singleTube_measurable.preimage (marginalPaths_continuous c).measurable)

theorem pairedTube_swap (c : CouplingParameter) (w : SourcePathBank horizon (Bool × Coord)) :
    pairedTube c (swapPaths c w) ↔ pairedTube c w := by
  simp only [pairedTube,swap_first,swap_second,and_comm]

def sourceTime (race : Bool) (c : CouplingParameter)
    (w : SourcePathBank horizon (Bool × Coord)) : ℝ :=
  originalPathSystem.recordTime horizon (marginalPaths c w) race 0

theorem sourceTime_measurable (race : Bool) (c : CouplingParameter) :
    Measurable (sourceTime race c) :=
  (originalPathSystem.recordTime_measurable horizon race 0).comp
    (marginalPaths_continuous c).measurable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The full original source law exchanges both marginal paths and their
native first times, while preserving the simultaneous innovation tube. -/
theorem source_order_symmetric (G : EquationGround Ω (Bool × Coord))
    (c : CouplingParameter) (race : Bool) :
    G.μ {ω | pairedTube c (sourcePaths (groundBrownian G) horizon ω) ∧
      sourceTime race identicalParameter (sourcePaths (groundBrownian G) horizon ω) <
        sourceTime race c (sourcePaths (groundBrownian G) horizon ω)} =
    G.μ {ω | pairedTube c (sourcePaths (groundBrownian G) horizon ω) ∧
      sourceTime race c (sourcePaths (groundBrownian G) horizon ω) <
        sourceTime race identicalParameter (sourcePaths (groundBrownian G) horizon ω)} := by
  let := G.probability
  let S := sourcePaths (groundBrownian G) horizon
  let ν := G.μ.map S
  let A := {w | pairedTube c w ∧ sourceTime race identicalParameter w < sourceTime race c w}
  have hmA : MeasurableSet A := (pairedTube_measurable c).inter
    (measurableSet_lt (sourceTime_measurable race identicalParameter)
      (sourceTime_measurable race c))
  have hpres : MeasurePreserving (swapPaths c) ν ν :=
    rowPathMap_preserving (groundBrownian G) _
      (fun i k ↦ by
        have hh := reflection_gram (coupling_circle c) i k
        by_cases hik : i=k
        · simpa only [hik,ite_true] using hh
        · simpa only [hik,ite_false] using hh) horizon
  have hh : ν ((swapPaths c) ⁻¹' A) = ν A := by
    rw [← Measure.map_apply hpres.measurable hmA,hpres.map_eq]
  rw [Measure.map_apply (sourcePaths_measurable _ _) (hmA.preimage hpres.measurable),
    Measure.map_apply (sourcePaths_measurable _ _) hmA] at hh
  apply hh.symm.trans
  apply measure_congr
  exact Filter.Eventually.of_forall fun ω ↦ propext (by
    change (pairedTube c (swapPaths c (S ω)) ∧
      sourceTime race identicalParameter (swapPaths c (S ω)) <
        sourceTime race c (swapPaths c (S ω))) ↔ _
    simp only [pairedTube_swap,sourceTime,swap_first,swap_second,S,mem_ofPred_eq])

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
