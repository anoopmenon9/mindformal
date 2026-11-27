import MindFormal.Run.A695LogicPaper.PaperMeasurable

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper
open scoped NNReal

/-- The literal native record is measurable at its own deterministic
horizon, before it can be used by a later causal scoring pulse. -/
theorem actual_history_adapted {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (c : Bool) :
    @Measurable Ω _ (E.ground.filtration H) _
      (fun ω ↦ nativeActionHistory ((E.supportHistory ω).native H c)) := by
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.1 H
  have hh : @Measurable Ω _ (E.ground.filtration H) _
      (fun ω ↦ (((E.supportHistory ω).toFinite H).coupledHistory c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp hm)
  convert hh using 1
  funext ω
  rw [(physical_coupled_solution ((E.supportHistory ω).toFinite H)).2 c]
  apply Subtype.ext
  funext j
  dsimp only [nativeActionHistory]
  rw [physicalGlobal_native_event]
  rfl

end
end MindFormal.A695LogicPaper.PrivatePaper
