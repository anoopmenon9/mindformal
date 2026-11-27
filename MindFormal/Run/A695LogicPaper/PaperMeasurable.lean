import MindFormal.Run.A695LogicPaper.DrawReceived
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Any fixed read of the literal tape is measurable in the actual finite
label history. The tape has no size cap; each finite label prefix has finitely
many possible command results. -/
theorem history_read_measurable {Γ Y : Type*} {N : ℕ} [MeasurableSpace Y]
    (initial : Tape Γ) (decode : Fin N → Command Γ) (read : Tape Γ → Y) :
    Measurable (fun h ↦ read (historyState initial decode h)) := by
  have hp : Measurable (fun p : ℕ × FiniteActionHistory (Fin N) ↦
      read (labelsState initial decode (prefixLabels p.2 p.1))) := by
    apply measurable_from_prod_countable_right
    intro k
    have hl : Measurable (fun h : FiniteActionHistory (Fin N) ↦ prefixLabels h k) := by
      apply Measurable.of_eval
      intro j
      exact ((measurable_pi_apply j.val).comp measurable_subtype_coe).snd
    exact (measurable_of_finite (fun labels : Fin k → Fin N ⊕ Unit ↦
      read (labelsState initial decode labels))).comp hl
  exact hp.comp (RetainedClock.nextIndex_measurable.prodMk measurable_id)

/-- The entire typed native history is measurable on the original ground.
It is the same schedule as the independently constructed finite physical run. -/
theorem actual_history_measurable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (c : Bool) :
    Measurable (fun ω ↦ nativeActionHistory ((E.supportHistory ω).native H c)) := by
  have hm := ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.1 H).mono
    (E.ground.filtration.le H) le_rfl
  have hh : Measurable (fun ω ↦ (((E.supportHistory ω).toFinite H).coupledHistory c).val) :=
    measurable_subtype_coe.comp ((measurable_pi_apply c).comp hm)
  convert hh using 1
  funext ω
  rw [(physical_coupled_solution ((E.supportHistory ω).toFinite H)).2 c]
  apply Subtype.ext
  funext j
  dsimp only [nativeActionHistory]
  rw [physicalGlobal_native_event]
  rfl

/-- A literal output word read after a finite native prefix is measurable.
This retains failed, missing and off-program V labels as actual tape updates. -/
theorem received_read_measurable {Γ Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (initial : Tape Γ) (decode : Fin N → Command Γ)
    (read : Tape Γ → Y) (k : ℕ) :
    Measurable (fun ω ↦ read (receivedPaper E initial decode ω k)) := by
  have hh := actual_history_measurable E E.horizon false
  have hp := historyTake_measurable.comp ((measurable_const (a := k+1)).prodMk hh)
  exact (history_read_measurable initial decode read).comp hp

end
end MindFormal.A695LogicPaper.PrivatePaper
