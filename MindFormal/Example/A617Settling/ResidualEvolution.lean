import MindFormal.Example.A617Settling.ResidualFields
import MindFormal.Example.A617Settling.Drift
import MindFormal.Run.A617Settling.Evolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Every residual preparation has the physical evolution used in the
settling estimates. All certificates below come from F5's residual solver. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def residualDriver (ε : ℝ) (w : A595Continuing.GroupSource A) (a : A) :
    C(ℝ≥0, MindState (Fin 1) 2 Unit Unit) :=
  ⟨fun t i ↦ ∑ j, (A595Continuing.groupConstantNoise .settling ε a).matrix i j *
    (w (.inl j) t - w (.inl j) 0), by fun_prop⟩

theorem residual_input_bounds (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A) (t : ℝ) :
    residualInput ε hε G complete s w a t 0 ∈ Icc (0 : ℝ) (5 / 2) := by
  change A595Continuing.received (A595Continuing.advanceBits s.2 _) a ∈ _
  constructor
  · exact (by norm_num : (0 : ℝ) ≤ 1).trans (A595Continuing.received_bounds _ a).1
  · exact (A595Continuing.received_bounds _ a).2

def residualEvolution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A) :
    Evolution 1 2 Unit Unit where
  data := coefficients ε
  start := (s.1 a).1
  path := residualPath ε hε G complete s w a
  driver := residualDriver ε w a
  driver_zero := by ext i; simp [residualDriver]
  driver_trace := by
    intro t i l
    simp [residualDriver, mindTrace, A595Continuing.groupConstantNoise,
      A595Continuing.groupMind, A595Continuing.mind, UnconfinedLearning.mind]
  input := residualInput ε hε G complete s w a
  pulse := residualPulsePath ε hε G complete s w a
  input_version := by
    intro H
    let D := residualSegment ε hε G complete H s w
    exact ⟨D.input D.history a,
      (D.equations.single D.history a).world.measurable _ (D.history (a,false)).property,
      (residual_fields_before ε hε G complete s w a H).1⟩
  input_nonneg := by
    intro t i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact (residual_input_bounds ε hε G complete s w a t).1
  pulse_mem := fun t i ↦ residualPulse_binary _ _ _ _ _
  solution := by
    intro H
    let D := residualSegment ε hε G complete H s w
    have hp :
        (⟨fun t : HorizonTime (H : ℝ) ↦
          (residualPath ε hε G complete s w a ⟨t, t.property.1⟩).val,
            continuous_subtype_val.comp
              ((residualPath ε hε G complete s w a).continuous.comp
              (continuous_subtype_val.subtype_mk _))⟩ :
          C(HorizonTime (H : ℝ), MindState (Fin 1) 2 Unit Unit)) =
          D.memberResponse D.history a := by
      ext t j
      exact congrArg (fun z : PhysicalState 1 2 Unit Unit ↦ z.val j)
        (residual_path_eq ε hε G complete s w a H ⟨t, t.property.1⟩ t.property.2)
    rw [hp]
    apply physicalSolution_data_before_transfer H.coe_nonneg (coefficients ε)
      (D.input D.history a) (D.pulse D.history a)
      (residualInput ε hε G complete s w a) (residualPulsePath ε hε G complete s w a)
      (fun t ht ↦ ((residual_fields_before ε hε G complete s w a H).1 ht).symm)
      (fun t ht ↦ ((residual_fields_before ε hε G complete s w a H).2 ht).symm)
      (s.1 a).1.val _ _
    exact residual_group_response_spec D D.history a

theorem residual_evolution_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    Measurable[G.filtration t] (fun ω ↦
      (residualEvolution ε hε G complete s (residualSources G ω) a).path t) :=
  residual_path_adapted ε hε G complete s a t

theorem residual_coordinate_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0)
    (j : UnconfinedLearning.Coord) :
    Measurable[G.filtration t] (fun ω ↦
      (residualEvolution ε hε G complete s (residualSources G ω) a).state t j) := by
  have h := (measurable_pi_apply j).comp (measurable_subtype_coe.comp
    (residual_evolution_adapted ε hε G complete s a t))
  simpa only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk,
    Real.toNNReal_coe, Function.comp_def] using h

end
end MindFormal.A617Settling
