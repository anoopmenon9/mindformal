import MindFormal.Run.A695LearningValue.ControlledPrefix
import MindFormal.Run.ReferenceConvolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- A verified complete reference supplies a controlled path. Its
activity reflection vanishes by I's nonnegative complete target. -/
def referenceControl (R : LearningReference d H)
    (hinput : ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U) :
    ControlledPath d H where
  start := R.start
  input := R.input
  mode := R.mode
  input_measurable := R.input_measurable
  mode_measurable := R.mode_measurable
  input_nonnegative := R.input_nonnegative
  mode_binary := R.mode_binary
  input_bound := hinput
  path := R.path
  initial := learningReference_initial R
  physical := R.physical

theorem referenceControl_driver (R : LearningReference d H)
    (hb : ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hd : PhysicalCoefficientRegularity d) :
    (referenceControl R hb).requiredDriver hd = 0 := by
  ext t c
  have he := congrArg (fun p ↦ p t c) (learningReference_floor_inactive R)
  change R.path t c = R.start.val c+
    (∫ s in (0:ℝ)..(t:ℝ),learningForcing d H.coe_nonneg R.input R.mode R.path s) c+0 at he
  change R.path t c-R.start.val c-
    (∫ s in (0:ℝ)..(t:ℝ),learningForcing d H.coe_nonneg R.input R.mode R.path s) c=0
  linarith

end
end MindFormal.A695LearningValue
