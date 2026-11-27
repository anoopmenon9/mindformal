import MindFormal.Example.A617PaperConsumers.FormationCalendar
import MindFormal.Run.A595Carried.FirstReturn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
attribute [local instance] Classical.propDecidable
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def world (ε : ℝ) (hε : 0 ≤ ε) (noise : ℝ) (B : EquationGround Ω Coord)
    (td : ℝ) (stage : Fin 3) (w : Word) : ConstructedWorld (mind ε noise) B where
  world := fun t h _ ↦ received ε td stage w (t, h)
  causal := {
    joint := (received_measurable ε td stage w).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (received_measurable ε td stage w).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨100 + 3 * ε, by positivity, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 100 + 3 * ε)).mpr fun i ↦ by
          change ‖received ε td stage w (t, actionPast t h) i‖ ≤ 100 + 3 * ε
          rw [Real.norm_eq_abs, abs_of_nonneg (received_bounds hε td stage w _ i).1]
          exact (received_bounds hε td stage w _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (received_bounds hε td stage w _ i).1
  off_sensed := by
    intro _ h _ t _ i hi
    exact received_off_sensed ε td stage w (t, actionPast t h) i hi

def experiment (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (td : ℝ) (stage : Fin 3) (w : Word) : StateExperiment Ω 6 2 Unit Unit Coord :=
  experimentWorld ε s hε hs B hB horizon (world ε hε.le s B td stage w)

theorem input_from_record (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (td : ℝ) (stage : Fin 3) (w : Word) (ω : Ω)
    (hω : (experiment ε s hε hs B hB td stage w).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    let G := (experiment ε s hε hs B hB td stage w).supportHistory ω
    G.input t = received ε td stage w
      (t, actionPast t (nativeActionHistory (G.native horizon false))) := by
  let E := experiment ε s hε hs B hB td stage w
  let G := E.supportHistory ω
  change G.input t = _
  rw [physicalGlobal_input_eq G horizon t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    E.world.world t (actionPast t ((G.toFinite horizon).coupledHistory false).val) ω
    else 0) = _
  rw [ite_eq_left hω, A595Carried.finite_history_native]
  rfl

end
end MindFormal.A617PaperConsumers.Formation
