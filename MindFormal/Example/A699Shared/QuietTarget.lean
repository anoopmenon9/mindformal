import MindFormal.Example.A699Shared.NativeQuietSolution
import MindFormal.Run.A699Shared.PhysicalScalarGlobal
import MindFormal.Run.A699Shared.GroundFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried AccessibleOutcome
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def quietTargetMap (P : Parameters) (z : (Fin N → ℝ) × CoholdingExample.State N) :
    Fin N → ℝ :=
  normalizedTarget (coefficients N P 1).activity.σ (coefficients N P 1).activity.g
    (assembledInputs (extendMindData (coefficients N P 1)) z.1 0 z.2)

theorem quietTargetMap_continuous (P : Parameters) :
    Continuous (quietTargetMap (N := N) P) := by
  have hd := (assembledDrift_localLipschitz (extendMindData (coefficients N P 1))
    (extendMindData_regular _ (coefficientRegular N P))).continuous
  have hc : Continuous (fun z : (Fin N → ℝ) × CoholdingExample.State N ↦
      assembledDrift (extendMindData (coefficients N P 1)) z.1 0 z.2) :=
    hd.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  apply continuous_pi
  intro i
  have he : (fun z : (Fin N → ℝ) × CoholdingExample.State N ↦ quietTargetMap P z i) =
      fun z ↦ assembledDrift (extendMindData (coefficients N P 1)) z.1 0 z.2 (.inr (.inl i)) /
        (P.ν : ℝ) + mindActivity z.2 i := by
    funext z
    change quietTargetMap P z i =
      (P.ν : ℝ) * (quietTargetMap P z i - mindActivity z.2 i) / P.ν +
        mindActivity z.2 i
    have hν : (P.ν : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast P.ν_pos)
    field_simp [hν]
    ring
  rw [he]
  exact (((continuous_apply (.inr (.inl i))).comp hc).div_const _).add
    ((continuous_apply (.inr (.inl i))).comp continuous_snd)

theorem quietTargetMap_bounds (P : Parameters)
    (z : (Fin N → ℝ) × CoholdingExample.State N) (i : Fin N) :
    0 ≤ quietTargetMap P z i ∧ quietTargetMap P z i ≤ 1 := by
  have hb := assembledTarget_bounds (extendMindData (coefficients N P 1)) z.1 0 z.2 i
  refine ⟨hb.1,hb.2.le.trans ?_⟩
  change 1 - (coefficients N P 1).activity.g ≤ 1
  rw [coefficients_g]
  norm_num

def quietNativeTarget (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  quietTargetMap P (C.input t, ((C.experiment (by omega) P e he G hG H).supportHistory ω).state t)

/-- The entire moving pool is progressive on the original ground.
Relation and value learning, trace and the native state are retained.
Boundedness is the normalized-pool bound, not a compact state constraint. -/
theorem quietNativeTarget_progressive (C : Calendar N) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N 1))
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    Progressive G.filtration (quietNativeTarget C P he G hG H) := by
  let E := C.experiment (by omega) P e he G hG H
  intro T
  have hs := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.1 T
  have hx := measurable_subtype_coe.comp hs
  let : MeasurableSpace Ω := G.filtration T
  have hu : Measurable (fun p : Iic T × Ω ↦ C.input p.1.val) :=
    C.measurable.comp (measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst))
  simpa only [quietNativeTarget,PhysicalGlobalData.state,PhysicalGlobalData.realPath,
    ContinuousMap.coe_mk,Real.toNNReal_coe,Function.comp_def] using
      ((quietTargetMap_continuous P).measurable.comp (hu.prodMk hx)).stronglyMeasurable

theorem quietNativeTarget_bounds (C : Calendar N) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N 1))
    (hG : CompletedEquationGround G) (H t : ℝ≥0) (ω : Ω) (i : Fin N) :
    0 ≤ quietNativeTarget C P he G hG H t ω i ∧
      quietNativeTarget C P he G hG H t ω i ≤ 1 := quietTargetMap_bounds P _ i

end
end MindFormal.A699Shared
