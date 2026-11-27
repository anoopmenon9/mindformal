import MindFormal.Example.ValueWitnesses.DiagnosticPair
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ValueWitnesses.DiagnosticPair
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Deterministic primitive data in the same diagnostic world. Both
native clocks and the returned-input feedback are solved by the existing
coupled constructor; no mode or desired history is assigned. -/
def coupledReference (reward : Bool) : PhysicalGlobalData 2 2 Unit Unit where
  data := mind.drift
  regular := canonicalPresence_regular_of_primitives _
    (ChoicePreparations.Awareness.admitted (by norm_num : (0:ℝ) < 1)).regular
    (ChoicePreparations.Awareness.admitted (by norm_num : (0:ℝ) < 1)).presence_derivative_lipschitz
  rate_nonneg := fun _ ↦ by norm_num [mind,ChoicePreparations.Awareness.mind,
    ChoicePreparations.Awareness.data,RationalMind.toInstance,EquationInstance.drift]
  start := start reward
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ h ↦ ChoicePreparations.Awareness.input h
  measurable := fun h _ ↦ (ChoicePreparations.Awareness.input_measurable.comp
    actionPast_measurable).comp
      ((measurable_id.max measurable_const).prodMk measurable_const)
  nonnegative := fun _ _ _ _ ↦ (ChoicePreparations.Awareness.input_bounds _).1
  bounded := fun _ _ _ _ ↦ ⟨2,by norm_num,fun _ _ ↦
    (ChoicePreparations.Awareness.input_bounds _).2⟩
  pause := mind.pause
  pause_pos := (ChoicePreparations.Awareness.admitted (by norm_num : (0:ℝ) < 1)).pause_positive
  reads := mind.reads

/-- The full LearningReference is extracted from the constructed native
coupled solution, with its actual action-dependent input and IV pulse. -/
def compatibleReference (reward : Bool) (H : ℝ≥0) : LearningReference mind.drift H :=
  let D := (coupledReference reward).toFinite H
  let h := D.coupledHistory
  let spec := physical_response_spec D h
  { start := start reward
    input := D.world.input (h false).val
    mode := historyPulse (D.pause true) (h true).val
    input_measurable := D.world.measurable _ (h false).property
    mode_measurable := historyPulse_measurable _ _
    input_nonnegative := fun t ht ↦ by
      simpa only [PhysicalWorld.input,max_eq_left ht.1] using
        D.world.nonnegative _ (h false).property t ht
    mode_binary := fun t _ i ↦ historyPulse_binary _ _ t i
    path := D.response h
    physical := spec.2.1
    integrable := spec.2.2.choose
    equation := spec.2.2.choose_spec }

theorem compatibleReference_initial (reward : Bool) (H : ℝ≥0) :
    (compatibleReference reward H).path ⟨0,le_rfl,H.coe_nonneg⟩ = (start reward).val :=
  learningReference_initial _

/-- Explicit compatibility of the constructed reference's pulse with
its own native first-focus and subsequent focus records. -/
theorem compatibleReference_mode (reward : Bool) (H : ℝ≥0) (t : ℝ)
    (ht : t ∈ Icc 0 (H:ℝ)) :
    (compatibleReference reward H).mode t = (coupledReference reward).pulse t := by
  funext i
  exact (physicalGlobal_pulse_eq (coupledReference reward) H t ht i).symm

theorem compatibleReference_input (reward : Bool) (H : ℝ≥0) (t : ℝ)
    (ht : t ∈ Icc 0 (H:ℝ)) :
    (compatibleReference reward H).input t = (coupledReference reward).input t :=
  (physicalGlobal_input_eq (coupledReference reward) H t ht).symm

end
end MindFormal.ValueWitnesses.DiagnosticPair
