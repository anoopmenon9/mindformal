import MindFormal.Example.A699Shared.CommonPrimitives
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic equal-input world is independent of the received records;
its causal and progressive laws are derived, with one bound before all histories. -/
def world (P : Parameters) (G : EquationGround Ω Coord) : ConstructedWorld (mind P) G where
  world := fun t _ _ _ ↦ P.input t
  causal := {
    joint := Measurable.of_eval fun _ ↦ P.input_measurable.comp
      (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun T ↦ by
      let : MeasurableSpace Ω := G.filtration T
      exact Measurable.of_eval fun _ ↦ P.input_measurable.comp
        (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall fun _ _ _ H hH ↦ by
      obtain ⟨U,hU,hb⟩ := P.input_bounded H hH
      refine ⟨U,hU,fun t ht ↦ ?_⟩
      change ‖fun _ : Fin 2 ↦ P.input t‖ ≤ U
      simpa only [pi_norm_const,Real.norm_eq_abs] using hb t ht }
  nonnegative := fun _ _ _ t ht _ ↦ P.input_nonnegative t ht
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def data (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 2 1 Unit Unit Coord :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ start P,measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) : PhysicalGlobalData 2 1 Unit Unit :=
  (data P G hG).toPhysicalNoiseData.globalData ω

theorem global_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global P G hG ω).state 0 = startValue P := by
  rw [physicalGlobal_state_zero]
  rfl

theorem loading_formula (P : Parameters) (G : EquationGround Ω Coord)
    (t : ℝ≥0) (ω : Ω) (c : Coord) :
    ((constantNoise P).noise G).driver.path t ω c =
      if mindFloor c then loading P c*G.brownian (source c) t ω else
        match c with
        | .inr (.inr (.inr _)) => 0
        | _ => loading P c*G.brownian (source c) t ω := by
  rcases c with c | (c | (c | c)) <;>
    simp [ConstantNoise.driver,constantLoading,ConstantInstanceNoise.noise,
      constantNoise,PageReductions.Flat.matrix,mindFloor,flat,source,loading]

theorem ae_fields (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (global P G hG ω).driver t =
        ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h, (global P G hG ω).read t h = fun _ ↦ P.input t) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1,hω.2.1⟩

end
end MindFormal.A699Shared.CommonNoise
