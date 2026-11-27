import MindFormal.Run.CurrentSegmentLaw
import MindFormal.Tools.ConditionalMomentClosure
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

namespace ResidualGroupData

def forcing (D : ResidualGroupData A H N n T Λ) (a : A) (t : ℝ) :=
  assembledDrift (D.equations.member a).data (D.input D.history a t)
    (D.pulse D.history a t)
    ((D.memberResponse D.history a).IccExtend D.equations.horizon_nonneg t)

theorem forcing_integrable (D : ResidualGroupData A H N n T Λ) (a : A) :
    IntervalIntegrable (D.forcing a) volume 0 H :=
  (residual_group_response_spec D D.history a).2.2.choose

def freePath (D : ResidualGroupData A H N n T Λ) (a : A) :=
  forcingInput D.equations.horizon_nonneg (D.forcing a) (D.forcing_integrable a)
    (D.equations.member a).start.val (D.equations.member a).driver

def push (D : ResidualGroupData A H N n T Λ) (a : A)
    (t : HorizonTime H) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) : ℝ :=
  if mindFloor j then floorRegulator (pathCoordinate (D.freePath a) j) t else 0

/-- All original scalar equations hold on the constructed residual group.
The complete assembled writers remain inside the integral, and the activity
floor contributes its actual regulator. No increment equation is a premise. -/
theorem coordinate_equation (D : ResidualGroupData A H N n T Λ) (a : A)
    (t : HorizonTime H) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    D.memberResponse D.history a t j = (D.equations.member a).start.val j +
      (∫ s in (0 : ℝ)..(t : ℝ), D.forcing a s j) +
      (D.equations.member a).driver t j + D.push a t j := by
  have hi : IntervalIntegrable (D.forcing a) volume 0 t := (D.forcing_integrable a).mono_set
    (by rw [uIcc_of_le t.property.1, uIcc_of_le D.equations.horizon_nonneg]
        exact Icc_subset_Icc le_rfl t.property.2)
  let proj : MindState (Fin (N a)) (n a) (T a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..(t : ℝ), D.forcing a s j) =
    (∫ s in (0 : ℝ)..(t : ℝ), D.forcing a s) j at hc
  have he := congrArg (fun x : C(HorizonTime H, MindState (Fin (N a)) (n a) (T a) (Λ a)) ↦ x t j)
    (residual_group_response_spec D D.history a).2.2.choose_spec
  change (if mindFloor j = true then floorReflection (pathCoordinate (D.freePath a) j)
    else pathCoordinate (D.freePath a) j) t = _ at he
  cases hj : mindFloor j
  · rw [hj] at he
    change (D.equations.member a).start.val j +
      (∫ s in (0 : ℝ)..(t : ℝ), D.forcing a s) j + (D.equations.member a).driver t j = _ at he
    simp only [push, hj, Bool.false_eq_true, ite_false, add_zero]
    rw [← hc] at he
    exact he.symm
  · rw [hj] at he
    change (D.equations.member a).start.val j +
      (∫ s in (0 : ℝ)..(t : ℝ), D.forcing a s) j + (D.equations.member a).driver t j +
      floorRegulator (pathCoordinate (D.freePath a) j) t = _ at he
    simp only [push, hj, ite_true]
    rw [← hc] at he
    exact he.symm

end ResidualGroupData

variable {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]
namespace CurrentSegmentProgram

def accumulatedDrift (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (p : P.State × Source) : ℝ :=
  (∫ t in (0 : ℝ)..H, (P.residual p).forcing a t j) +
    (P.residual p).push a ⟨H, P.horizon_nonneg, le_rfl⟩ j

/-- Invariance of the BUILT segment kernel implies its complete integrated
balance. Invariance and finite moments are regime holds. Zero mean of the
fresh driver is explicit; no stopping-time Brownian identification is inferred
from the arbitrary source type of a segment program. -/
theorem integrated_balance (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure P.State)
    [IsProbabilityMeasure π] (hπ : P.Invariant ν π)
    (a : A) (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a))
    (h0 : Integrable (fun p : P.State × Source ↦ (p.1.1 a).1.val j) (π.prod ν))
    (hD : Integrable (P.accumulatedDrift a j) (π.prod ν))
    (hM : Integrable (fun p : P.State × Source ↦
      P.driver p.2 a ⟨H, P.horizon_nonneg, le_rfl⟩ j) (π.prod ν))
    (hmean : (∫ p : P.State × Source,
      P.driver p.2 a ⟨H, P.horizon_nonneg, le_rfl⟩ j ∂(π.prod ν)) = 0) :
    (∫ p, P.accumulatedDrift a j p ∂(π.prod ν)) = 0 := by
  have hdist : IdentDistrib P.update Prod.fst (π.prod ν) (π.prod ν) := by
    refine ⟨P.update_measurable.aemeasurable, measurable_fst.aemeasurable, ?_⟩
    rw [P.invariant_update ν π hπ, Measure.map_fst_prod, measure_univ, one_smul]
  have hm : Measurable (fun s : P.State ↦ (s.1 a).1.val j) :=
    (measurable_pi_apply j).comp
      (measurable_subtype_coe.comp (((measurable_pi_apply a).comp measurable_fst).fst))
  apply stationary_increment_balance h0 hD hM hmean (hdist.comp hm)
  apply Filter.Eventually.of_forall
  intro p
  have he := (P.residual p).coordinate_equation a ⟨H, P.horizon_nonneg, le_rfl⟩ j
  change (P.residual p).memberResponse (P.residual p).history a
    ⟨H, P.horizon_nonneg, le_rfl⟩ j = _
  rw [he]
  change (p.1.1 a).1.val j + _ + _ + _ = _
  unfold accumulatedDrift
  change (p.1.1 a).1.val j + (∫ s in (0 : ℝ)..H, (P.residual p).forcing a s j) +
      P.driver p.2 a ⟨H, P.horizon_nonneg, le_rfl⟩ j +
      (P.residual p).push a ⟨H, P.horizon_nonneg, le_rfl⟩ j = _
  ring

end CurrentSegmentProgram
end
end MindFormal
