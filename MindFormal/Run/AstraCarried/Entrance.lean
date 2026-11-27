import MindFormal.Run.AstraCarried.Handoff

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
variable {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The state neighborhood at a paid cut is known then. This event
contains no future read or innovation restriction. Native records and
residual clocks remain those of the same experiment. -/
def entrance (E : StateExperiment Ω N n T Λ J) (c : ℝ≥0)
    (z : MindState (Fin N) n T Λ) (δ : ℝ) : Set Ω :=
  {ω | ‖(E.supportHistory ω).state c - z‖ < δ}

theorem entrance_known (E : StateExperiment Ω N n T Λ J) (c : ℝ≥0)
    (z : MindState (Fin N) n T Λ) (δ : ℝ) :
    MeasurableSet[E.ground.filtration c] (entrance E c z δ) := by
  have hp := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 c
  change Measurable[E.ground.filtration c]
    (fun ω ↦ (E.supportHistory ω).path c) at hp
  have hv : Measurable[E.ground.filtration c]
      (fun ω ↦ (E.supportHistory ω).state c) := by
    convert measurable_subtype_coe.comp hp using 1
    funext ω
    change ((E.supportHistory ω).path (c : ℝ).toNNReal).val =
      ((E.supportHistory ω).path c).val
    rw [Real.toNNReal_coe]
  have hB : MeasurableSet {s : MindState (Fin N) n T Λ | ‖s - z‖ < δ} :=
    measurableSet_lt (measurable_id.sub_const z).norm measurable_const
  exact hB.preimage hv

theorem entrance_stopped_known (E : StateExperiment Ω N n T Λ J) (c : ℝ≥0)
    (z : MindState (Fin N) n T Λ) (δ : ℝ) :
    MeasurableSet[(isStoppingTime_const E.ground.filtration c).measurableSpace]
      (entrance E c z δ) := by
  rw [IsStoppingTime.measurableSpace_const]
  exact entrance_known E c z δ

end
end MindFormal.AstraCarried
