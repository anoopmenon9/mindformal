import MindFormal.Example.CompanionNativeSupport.ReleaseObservation
import MindFormal.Run.CompanionNativeSupport.SourceCoupling
import MindFormal.Tools.CompanionNativeSupport.RotationalTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory A695LearningValue
open DeterministicBrownianShift.Joint
open scoped NNReal Topology ENNReal
attribute [local instance] Classical.propDecidable

def identicalParameter : CouplingParameter := ⟨1,by norm_num,le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded measurable read of the actual complete native observation.
It equals the untruncated observation on every certified good event. -/
def boundedNativeObservation (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) : Observation :=
  let p := nativeObservation B hB ω
  (if ‖p.1‖ ≤ 5 then p.1 else 0,p.2)

theorem bounded_observation_binding (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ, boundedNativeObservation B hB ω = sourceObservation
      (sourcePaths (originalBrownian B) horizon ω) := by
  filter_upwards [original_path_binding B hB,original_history_binding B hB] with ω hp hh
  apply Prod.ext
  · change (if ‖(nativeObservation B hB ω).1‖ ≤ 5 then
      (nativeObservation B hB ω).1 else 0) = _
    change (if ‖nativeCompactPath ((experiment B hB).supportHistory ω) horizon‖ ≤ 5 then
      nativeCompactPath ((experiment B hB).supportHistory ω) horizon else 0) = _
    rw [hp]
    rfl
  · funext p
    exact congrArg (fun h : FiniteActionHistory (Fin 6) ↦ (h.val p.2).1) (hh p.1)

theorem bounded_observation_eq (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ω : Ω)
    (hg : (experiment B hB).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : A617PaperConsumers.Formation.Billed,
      |((experiment B hB).supportHistory ω).driver t.toNNReal
        (A617PaperConsumers.Formation.billedRow d)| ≤ radius) :
    boundedNativeObservation B hB ω = nativeObservation B hB ω := by
  change (if ‖(nativeObservation B hB ω).1‖ ≤ 5 then
    (nativeObservation B hB ω).1 else 0,_) = _
  have hp : ‖(nativeObservation B hB ω).1‖ ≤ 5 := original_compact_bound B hB ω hg hn
  rw [ite_eq_left hp]

def bankObservation (w : SourcePathBank horizon (Bool × Coord)) : Observation :=
  sourceObservation (fun i ↦ w (true,i))

theorem bankObservation_measurable : Measurable bankObservation :=
  sourceObservation_measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (true,i))

theorem bankObservation_memLp (ν : Measure (SourcePathBank horizon (Bool × Coord)))
    [IsFiniteMeasure ν] : MemLp bankObservation 1 ν :=
  MemLp.of_bound bankObservation_measurable.aestronglyMeasurable 5
    (.of_forall fun _ ↦ sourceObservation_bound _)

theorem bank_observation_limit (G : EquationGround Ω (Bool × Coord)) :
    TendstoInMeasure G.μ
      (fun c : CouplingParameter ↦ fun ω ↦ bankObservation
        (rotateMap horizon c.val (couplingSine c) (sourcePaths (groundBrownian G) horizon ω)))
      (𝓝 identicalParameter)
      (fun ω ↦ bankObservation (sourcePaths (groundBrownian G) horizon ω)) := by
  have := G.probability
  exact source_rotation_limit_original (groundBrownian G) horizon bankObservation
    bankObservation_measurable
    (bankObservation_memLp (G.μ.map (sourcePaths (groundBrownian G) horizon)))

theorem coupled_bounded_binding (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    (fun ω ↦ bankObservation (rotateMap horizon c.val (couplingSine c)
      (sourcePaths (groundBrownian G) horizon ω))) =ᵐ[G.μ]
      boundedNativeObservation (coupledGround G c) (coupledGround_completed G hG c) := by
  filter_upwards [coupled_compact_sources G c horizon,
    bounded_observation_binding (coupledGround G c) (coupledGround_completed G hG c)]
    with ω hs ho
  exact (congrArg sourceObservation hs).trans ho.symm

/-- The entire original native compact state and both first/second event
time reads converge in probability under the declared marginal coupling,
with the state truncation inactive on the good events. -/
theorem native_bounded_observation_limit (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) :
    TendstoInMeasure G.μ
      (fun c : CouplingParameter ↦ boundedNativeObservation (coupledGround G c)
        (coupledGround_completed G hG c))
      (𝓝 identicalParameter)
      (boundedNativeObservation (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter)) := by
  have hbase : (fun ω ↦ bankObservation (sourcePaths (groundBrownian G) horizon ω)) =ᵐ[G.μ]
      boundedNativeObservation (coupledGround G identicalParameter)
        (coupledGround_completed G hG identicalParameter) := by
    convert coupled_bounded_binding G hG identicalParameter using 1
    funext ω
    congr 1
    funext i
    rcases i with ⟨i,k⟩
    cases i <;> simp [identicalParameter,couplingSine,rotateMap,rotatePaths]
  exact (bank_observation_limit G).congr (coupled_bounded_binding G hG) hbase

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
