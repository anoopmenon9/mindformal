import MindFormal.Tools.CompanionNativeSupport.SourceRotations
import MindFormal.Tools.CompanionNativeSupport.MeasurableTransport
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal Topology ENNReal

variable {Ω K E : Type*} [MeasurableSpace Ω] [Fintype K]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : Bool × K → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup E]

omit [Fintype K] in
/-- Every integrable measurable compact-source observation is continuous
in probability under the declared original marginal-preserving coupling. -/
theorem source_rotation_limit [Finite K] (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : SourcePathBank H (Bool × K) → E)
    (hf : MemLp f 1 (μ.map (sourcePaths hB H))) :
    TendstoInMeasure (μ.map (sourcePaths hB H))
      (fun c : Icc (-1 : ℝ) 1 ↦ fun w ↦
        f (rotateMap H c.val (Real.sqrt (1 - c.val ^ 2)) w))
      (𝓝 (⟨1,by norm_num,le_rfl⟩ : Icc (-1 : ℝ) 1)) f := by
  let := Fintype.ofFinite K
  let top : Icc (-1 : ℝ) 1 := ⟨1,by norm_num,le_rfl⟩
  let rot := fun c : Icc (-1 : ℝ) 1 ↦
    rotateMap (K := K) H c.val (Real.sqrt (1 - c.val ^ 2))
  have hc₀ : Continuous (fun c : Icc (-1 : ℝ) 1 ↦
      (c.val,Real.sqrt (1 - c.val ^ 2))) := by fun_prop
  have hc : Continuous rot := (rotateMap_continuous H).comp hc₀
  have hcircle (c : Icc (-1 : ℝ) 1) :
      c.val ^ 2 + Real.sqrt (1 - c.val ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (show 0 ≤ 1 - c.val ^ 2 by nlinarith [c.property.1,c.property.2])]
    ring
  have hid : ∀ w, rot top w = w := by
    intro w
    funext i
    rcases i with ⟨i,k⟩
    cases i <;> simp [rot,top,rotateMap,rotatePaths]
  have : SecondCountableTopology (SourcePathBank H (Bool × K)) := inferInstance
  have : CompleteSpace (SourcePathBank H (Bool × K)) := inferInstance
  have : IsFiniteMeasure (μ.map (sourcePaths hB H)) := inferInstance
  have hh := measurable_transport_limit (μ.map (sourcePaths hB H))
    (μ.map (sourcePaths hB H)) f hf (hc.tendsto top)
    (fun c ↦ rotateMap_preserving hB (hcircle c) H)
    (rotateMap_preserving hB (hcircle top) H)
  simpa only [hid] using hh

omit [Fintype K] in
/-- The same limit on the original underlying Brownian realization. -/
theorem source_rotation_limit_original [Finite K]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : SourcePathBank H (Bool × K) → E) (hm : Measurable f)
    (hf : MemLp f 1 (μ.map (sourcePaths hB H))) :
    TendstoInMeasure μ
      (fun c : Icc (-1 : ℝ) 1 ↦ fun ω ↦
        f (rotateMap H c.val (Real.sqrt (1 - c.val ^ 2)) (sourcePaths hB H ω)))
      (𝓝 (⟨1,by norm_num,le_rfl⟩ : Icc (-1 : ℝ) 1))
      (fun ω ↦ f (sourcePaths hB H ω)) := by
  have hh := source_rotation_limit hB H f hf
  intro ε hε
  convert hh ε hε using 1
  funext c
  have hm' : Measurable (fun w : SourcePathBank H (Bool × K) ↦
      f (rotateMap H c.val (Real.sqrt (1 - c.val ^ 2)) w)) :=
    hm.comp (rotateMap H c.val (Real.sqrt (1 - c.val ^ 2))).continuous.measurable
  exact (Measure.map_apply (sourcePaths_measurable hB H)
    (measurableSet_le measurable_const (hm'.edist hm))).symm

end
end MindFormal.CompanionNativeSupport
