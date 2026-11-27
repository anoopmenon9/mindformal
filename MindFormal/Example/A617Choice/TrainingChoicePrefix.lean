import MindFormal.Example.A617Choice.TrainingChoiceEvent
import MindFormal.Run.A617Choice.ExperimentPrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}
  {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
  (C : ChoicePlan A z b σstar Qu δ tol bmin p query)
  {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
  (clock : ClockSource B C.clockRate C.clockLaw)

/-- Counterfactual menus use one and the same acquired preparation on the
same original sources. Both record clocks and their pulse/return feedback
are already included in coupled uniqueness, rather than synchronized by a
path or record hypothesis. -/
theorem query_prefix (j : J) (u v : Fin (d + 3) → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc (0 : ℝ) C.horizon,
      ((C.queryExperiment B hB clock j u hu).supportHistory ω).state t =
        ((C.queryExperiment B hB clock j v hv).supportHistory ω).state t := by
  let E := C.queryExperiment B hB clock j u hu
  let F := C.queryExperiment B hB clock j v hv
  have hTH : C.horizon ≤ C.readHorizon j := by
    exact le_add_of_nonneg_right (C.read j).data.blank.coe_nonneg |>.trans
      (le_add_of_nonneg_right (C.read j).data.query.coe_nonneg)
  apply experiments_world_before E F rfl rfl (fun _ ↦ rfl)
    (constantNoise C.parameters) C.horizon hTH hTH
  · intro ω t ht h
    change program B C.clockRate C.clockLaw clock C.clockCut C.horizon
      (C.read j).data.blank 0 (trainInput C.parameters (C.certificate j).U (C.recipe.reward j))
      ((C.read j).data.blankInput (T := C.horizon)) ((C.read j).data.queryInput (T :=
        C.horizon) u) ω t + _ =
      program B C.clockRate C.clockLaw clock C.clockCut C.horizon
        (C.read j).data.blank 0
        (trainInput C.parameters (C.certificate j).U (C.recipe.reward j))
        ((C.read j).data.blankInput (T := C.horizon)) ((C.read j).data.queryInput (T :=
          C.horizon) v) ω t + _
    simp only [program, ht.2.le, ite_true]

end
end MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
