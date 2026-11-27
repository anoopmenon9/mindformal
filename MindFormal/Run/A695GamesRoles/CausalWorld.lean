import MindFormal.Run.GroupsWorld.PrimitiveWorld
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    {N : A → ℕ} (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- A bounded measurable primitive stream is evaluated only on the strict
past of the native records. This constructor does not inspect a mind or
postulate any act, acquisition outcome or favorable event. -/
def causalWorld (stream : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N)
    (meas : Measurable (fun p : ℝ≥0×((a : A) → FiniteActionHistory (Fin (N a))) ↦
      stream p.1 p.2)) (U : ℝ) (hU : 0 ≤ U)
    (bounded : ∀ t h, ‖stream t h‖ ≤ U) (positive : ∀ t h, 0 ≤ stream t h) :
    PrimitiveWorld (A := A) (N := N) μ ℱ (fun _ ↦ Finset.univ) where
  emit := fun t h _ ↦ stream t h
  joint := by
    let past : ℝ≥0×(ActionHistories A N×Ω)→((a : A) → FiniteActionHistory (Fin (N a))) :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact meas.comp (measurable_fst.prodMk hp)
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    let past : Iic H×(ActionHistories A N×Ω)→((a : A) → FiniteActionHistory (Fin (N a))) :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact meas.comp ((measurable_subtype_coe.comp measurable_fst).prodMk hp)
  common_bound := .of_forall fun _ _ _ ↦ ⟨U,hU,fun t _ ↦ bounded t _⟩
  nonnegative := fun t h _ ↦ positive t _
  off_sensed := fun _ _ _ _ i hi ↦ (hi (Finset.mem_univ i)).elim

end
end MindFormal.A695GamesRoles
