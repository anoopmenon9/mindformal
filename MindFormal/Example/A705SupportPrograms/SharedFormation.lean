import MindFormal.Example.A705SupportPrograms.SharedMind
import MindFormal.Example.A617PaperConsumers.FormationWorld

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's experiment on the shared completion: one of three preparations (naive quiet; retained
`A = B = 100` on `[0, 4000]`; rehearsed, the same then `A = B = .5` on `[5000, 14000]`) to the
common `T₀ = 14010`, then one fixed fifteen-word query interface (letter `k` gives `.5` to `A` or
`B` on `[T₀+4k, T₀+4k+.3]`), every other port zero including both primary ports, inputs
independent of acts, horizon `14018.3`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
open A617PaperConsumers.Formation (Word ready horizon preparation wordInput readTime received)
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The formation world: preparation before `T₀`, the word interface from `T₀`; no primary
delivery and no return (`received` at delivery amplitude zero). -/
def formationWorld (B : EquationGround Ω Coord) (stage : Fin 3) (w : Word) :
    ConstructedWorld (mind amplitude) B where
  world := fun t h _ ↦ received 0 0 stage w (t, h)
  causal := {
    joint := (A617PaperConsumers.Formation.received_measurable 0 0 stage w).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (A617PaperConsumers.Formation.received_measurable 0 0 stage w).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨100 + 3 * 0, by positivity, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 100 + 3 * 0)).mpr fun i ↦ by
          change ‖received 0 0 stage w (t, actionPast t h) i‖ ≤ 100 + 3 * 0
          rw [Real.norm_eq_abs, abs_of_nonneg
            (A617PaperConsumers.Formation.received_bounds le_rfl 0 stage w _ i).1]
          exact (A617PaperConsumers.Formation.received_bounds le_rfl 0 stage w _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦
    (A617PaperConsumers.Formation.received_bounds le_rfl 0 stage w _ i).1
  off_sensed := by
    intro _ h _ t _ i hi
    exact A617PaperConsumers.Formation.received_off_sensed 0 0 stage w (t, actionPast t h) i hi

/-- 06.14's experiment: the shared completion at 02.1's amplitude from the common start. -/
def formationExperiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) : StateExperiment Ω 6 2 Unit Unit Coord :=
  experimentWorld amplitude amplitude_pos B hB horizon (formationWorld B stage w)

/-- The received input: preparation before `T₀`, the word letters from `T₀`, nothing else. -/
theorem received_zero (stage : Fin 3) (w : Word) (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) :
    received 0 0 stage w p i = if p.1 < ready then preparation stage p.1 i else wordInput w p.1 i := by
  unfold received
  split_ifs <;> simp

theorem formation_input (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) (ω : Ω)
    (hω : (formationExperiment B hB stage w).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 6) :
    ((formationExperiment B hB stage w).supportHistory ω).input t i =
      if t < ready then preparation stage t i else wordInput w t i := by
  let E := formationExperiment B hB stage w
  let G := E.supportHistory ω
  change G.input t i = _
  rw [physicalGlobal_input_eq G horizon t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    E.world.world t (actionPast t ((G.toFinite horizon).coupledHistory false).val) ω
    else 0) i = _
  rw [ite_eq_left hω]
  exact received_zero stage w _ i

end
end MindFormal.A705SupportPrograms.Shared
