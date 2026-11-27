import MindFormal.Run.SupportRecords
import MindFormal.Tools.StoppedWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The actual rating act's clock followed by the procedure's fixed delay. -/
def nativePrompt (k : ℕ) (delay : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  (E.supportHistory ω).hitTime false k+delay

/-- A real representative, used only on completed rating histories. -/
def nativePromptValue (k : ℕ) (delay : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  ((E.supportHistory ω).event false k).elim 0 (fun p ↦ p.1.toNNReal)+delay

theorem isStoppingTime_nativePrompt (k : ℕ) (delay : ℝ≥0) :
    IsStoppingTime E.ground.filtration (E.nativePrompt k delay) := by
  exact isStoppingTime_add_const
    ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.2.2 false k) delay

theorem nativePrompt_eq_value_of_label (k : ℕ) (delay : ℝ≥0) {ω : Ω} {i : Fin N}
    (hi : ((E.supportHistory ω).event false k).map Prod.snd=some i) :
    E.nativePrompt k delay ω=E.nativePromptValue k delay ω := by
  cases he : (E.supportHistory ω).event false k with
  | none => simp [he] at hi
  | some p => simp only [nativePrompt,nativePromptValue,PhysicalGlobalData.hitTime,he,Option.elim_some,WithTop.coe_add]

end
end MindFormal.StateExperiment
