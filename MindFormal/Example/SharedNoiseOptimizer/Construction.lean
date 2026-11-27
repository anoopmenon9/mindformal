import MindFormal.Example.SharedNoiseOptimizer.Primitives
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Causal world, compatible finite-horizon solutions and original-source
realization of the OC18 primitive family. A finite first act is not asserted. -/

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC18: the equal constant positive inputs form a constructed
causal world, with a common bound for all histories on the original ground.
Neither a quiet focus schedule nor a stopped future floor is an input. -/
def world (P : Parameters) (G : EquationGround Ω Coord) : ConstructedWorld (mind P) G where
  world := fun _ _ _ _ ↦ P.input
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦ by
      refine ⟨P.input, P.input_pos.le, fun _ _ ↦ ?_⟩
      change ‖fun _ : Fin 2 ↦ P.input‖ ≤ P.input
      simp only [pi_norm_const, Real.norm_eq_abs, abs_of_pos P.input_pos, le_refl] }
  nonnegative := fun _ _ _ _ _ _ ↦ P.input_pos.le
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- 03.19 OC18: admitted constant data are built from the primitive mind,
causal world, deterministic physical start and completed equation ground.
There is no supplied run, finite action, value-gap preservation or symmetry. -/
def data (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 2 1 Unit Unit Coord :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ start P, measurable_const⟩

/-- 03.19 OC18: the existing physical constructor determines global data
from the admitted constant source family. Its compatible finite-horizon
solutions supply continuation; event censoring only restricts the horizon. -/
def global (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) : PhysicalGlobalData 2 1 Unit Unit :=
  (data P G hG).toPhysicalNoiseData.globalData ω

/-- 03.19 OC18: the constructed physical run starts at the explicit
zero activities/traces, equal relations and deliberately unequal values. -/
theorem global_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global P G hG ω).state 0 = startValue P := by
  rw [physicalGlobal_state_zero]
  rfl

/-- 03.19 OC18: the constructed solution continues consistently on every
finite horizon. Its global path restricts to the independently constructed
native coupled solution, retaining the complete writers and actual records. -/
theorem global_horizon (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H t : ℝ≥0) (ht : t ≤ H) :
    (global P G hG ω).path t =
      ((global P G hG ω).toFinite H).coupledPath ⟨t, t.property, ht⟩ :=
  physicalGlobal_path_eq (global P G hG ω) H t ht

/-- 03.19 OC18: each innovation row uses its declared original Brownian
source, with all C2-required amplitudes positive and trace rows zero. -/
theorem loading_formula (P : Parameters) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) (c : Coord) :
    ((constantNoise P).noise G).driver.path t ω c =
      if mindFloor c then loading P c * G.brownian (source c) t ω else
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => loading P c * G.brownian (source c) t ω := by
  rcases c with c | (c | (c | c)) <;>
    simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
      constantNoise, PageReductions.Flat.matrix, mindFloor, flat, source, loading]

/-- 03.19 OC18: a single original-ground event identifies the physical
constructor's driver and constant input at every time and history, rather
than replacing the activity source by new or independently conditioned noise. -/
theorem ae_fields (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (global P G hG ω).driver t =
        ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h, (global P G hG ω).read t h = fun _ ↦ P.input) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1, hω.2.1⟩

/-- 03.19 OC18: the constructed physical innovations are shared within
each of the three groups on one original-ground event at every time. This is
noise equality only; equality of the solved state coordinates is still owed. -/
theorem ae_shared_drivers (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (global P G hG ω).driver t (.inr (.inl 0)) =
        (global P G hG ω).driver t (.inr (.inl 1)) ∧
      (∀ i j, (global P G hG ω).driver t (.inl (i,j)) =
        (global P G hG ω).driver t (.inl (0,0))) ∧
      (∀ i, (global P G hG ω).driver t (.inr (.inr (.inl (i,0,())))) =
        (global P G hG ω).driver t (.inr (.inr (.inl (0,0,()))))) := by
  filter_upwards [ae_fields P G hG] with ω hω
  intro t
  simp only [hω.1 t, loading_formula, mindFloor, source, loading]
  exact ⟨rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end
end MindFormal.SharedNoiseOptimizer
