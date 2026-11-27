import MindFormal.Example.A617Settling.ResidualEvolution
import MindFormal.Example.A617Settling.EvolutionValues
import MindFormal.Example.A617Settling.EvolutionRelation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The original sources and coordinates of the full residual process. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

export Evolution (valueEta valueEta_pos valueFactor valueFactorRate
  valueFactor_continuous valueFactorRate_continuous valueFactor_derivative
  valueFactor_ac valueFactor_bounds transformedValue transformedNoise
  transformed_value_control transformed_value_equation relation_block_bound
  relationDamping_integrable native_activity_trace_excitation native_activity_upper
  trace_block_upper)

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def native (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) :=
  residualEvolution ε hε G complete s (residualSources G ω) a

theorem native_coefficients (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) :
    (native ε hε G complete s a ω).data = coefficients ε := rfl

theorem native_state_zero (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) :
    (native ε hε G complete s a ω).state 0 = (s.1 a).1.val :=
  Evolution.state_zero _

theorem native_path_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    Measurable[G.filtration t] (fun ω ↦ (native ε hε G complete s a ω).path t) :=
  residual_evolution_adapted ε hε G complete s a t

theorem native_coordinate_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (j : UnconfinedLearning.Coord) :
    Measurable[G.filtration t] (fun ω ↦ (native ε hε G complete s a ω).state t j) :=
  residual_coordinate_adapted ε hε G complete s a t j

theorem native_input_bounds (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) (t : ℝ) :
    (native ε hε G complete s a ω).input t 0 ∈ Icc (0 : ℝ) (5 / 2) :=
  residual_input_bounds ε hε G complete s _ a t

theorem native_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (j : UnconfinedLearning.Coord)
    (hj : ∀ w : A595Continuing.GroupSource A, ∀ t,
      residualDriver ε w a t j = ε * (w (.inl (a,j)) t - w (.inl (a,j)) 0)) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s a ω).driver t j = ε * G.brownian (a,j) t ω := by
  filter_upwards [residual_source_identification G,
    (G.isBrownian (a,j)).eval_zero_ae_eq_zero] with ω hω hz t
  change residualDriver ε (residualSources G ω) a t j = _
  rw [hj, hω, hω, hz, sub_zero]

theorem native_activity_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s a ω).driver t (.inr (.inl 0)) =
        ε * G.brownian (a, .inr (.inl 0)) t ω := by
  apply native_innovation ε hε G complete s a
  intro w t
  simp [residualDriver, A595Continuing.groupConstantNoise, A595Continuing.groupMind,
    A595Continuing.mind, UnconfinedLearning.mind, Fintype.sum_prod_type]

theorem native_relation_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s a ω).driver t (.inl (0, 0)) =
        ε * G.brownian (a, .inl (0, 0)) t ω := by
  apply native_innovation ε hε G complete s a
  intro w t
  simp [residualDriver, A595Continuing.groupConstantNoise, A595Continuing.groupMind,
    A595Continuing.mind, UnconfinedLearning.mind, Fintype.sum_prod_type]

theorem native_value_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s a ω).driver t (.inr (.inr (.inl (0,b,())))) =
        ε * G.brownian (a, .inr (.inr (.inl (0,b,())))) t ω := by
  apply native_innovation ε hε G complete s a
  intro w t
  fin_cases b <;> simp [residualDriver, A595Continuing.groupConstantNoise, A595Continuing.groupMind,
    A595Continuing.mind, UnconfinedLearning.mind, Fintype.sum_prod_type]

end
end MindFormal.A617Settling.Residual
