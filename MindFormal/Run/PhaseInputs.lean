import MindFormal.Run.WorldProcess
import MindFormal.Run.SupportHistory
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- A phase-specific primitive world bound reaches the actual strict-past
input. Its history is the existing native record, not an assigned input. -/
theorem input_mem_of_history_bound {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) {t : ℝ} (ht : 0 ≤ t)
    {U : Set (Fin N → ℝ)}
    (hU : ∀ hist, ChronologicalHistory hist → strictPastInput E.world.world t hist ω ∈ U) :
    (E.supportHistory ω).input t ∈ U := by
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal ω
  rw [ite_eq_left hgood] at he
  change (E.supportHistory ω).input t.toNNReal = strictPastInput E.world.world t.toNNReal
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val ω at he
  rw [← Real.coe_toNNReal t ht]
  rw [he]
  simpa only [Real.coe_toNNReal t ht] using hU _
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).property

end
end MindFormal.StateExperiment
