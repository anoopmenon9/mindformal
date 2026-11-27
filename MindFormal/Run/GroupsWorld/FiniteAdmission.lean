import MindFormal.Run.GroupsWorld.Admission
set_option linter.style.header false

/-! A finite constant-loading corner can be embedded in the full row
interface without changing its original source coefficients. This adapter
is used for finite existential witnesses only. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

theorem deterministicAdmissionOfFinite (hI : InstanceAdmission I) : DeterministicAdmission I where
  value_dimension := hI.value_dimension
  horizon_positive := hI.horizon_positive
  horizon_distinct := hI.horizon_distinct
  rate_positive := hI.rate_positive
  rate_distinct := hI.rate_distinct
  learning_positive := hI.learning_positive
  binding_positive := hI.binding_positive
  binding_lt_one := hI.binding_lt_one
  awareness_nonnegative := hI.awareness_nonnegative
  pause_positive := hI.pause_positive
  primary_sensed := hI.primary_sensed
  regular := hI.regular
  drive_bounded_lipschitz := hI.drive_bounded_lipschitz
  presence_differentiable := hI.presence_differentiable
  presence_derivative_lipschitz := hI.presence_derivative_lipschitz
  transform_bounded_lipschitz := hI.transform_bounded_lipschitz
  response_bounded_lipschitz := hI.response_bounded_lipschitz
  attention_bounded_lipschitz := hI.attention_bounded_lipschitz
  output_bounded_lipschitz := hI.output_bounded_lipschitz
  transform_growth := hI.transform_growth
  residue_growth := hI.residue_growth
  presence_growth := hI.presence_growth
  delivery_lipschitz := hI.delivery_lipschitz
  delivery_growth := hI.delivery_growth
  attention_lipschitz := hI.attention_lipschitz
  output_lipschitz := hI.output_lipschitz
  attention_growth := hI.attention_growth
  output_growth := hI.output_growth
  drive_nonnegative := hI.drive_nonnegative
  drive_input_monotone := hI.drive_input_monotone
  drive_attended := hI.drive_attended
  drive_magnitude_monotone := hI.drive_magnitude_monotone
  drive_magnitude_bounded := hI.drive_magnitude_bounded
  drive_zero := hI.drive_zero
  presence_nonnegative := hI.presence_nonnegative
  presence_monotone := hI.presence_monotone
  presence_zero := hI.presence_zero
  gain_positive := hI.gain_positive
  gain_monotone := hI.gain_monotone
  delivery_nonnegative := hI.delivery_nonnegative
  delivery_zero := hI.delivery_zero
  response_zero := hI.response_zero
  response_monotone := hI.response_monotone
  attention_activity_monotone := hI.attention_activity_monotone
  attention_value_monotone := hI.attention_value_monotone
  output_activity_monotone := hI.output_activity_monotone
  output_value_monotone := hI.output_value_monotone

def finiteLoading (a : CoordinateIndex (Fin N) n V Λ → J → ℝ) :
    HilbertLoading (CoordinateIndex (Fin N) n V Λ) J :=
  WithLp.toLp 2 (fun i ↦ ⟨a i, Memℓp.all _⟩)

omit [Fintype V] [Fintype Λ] in
@[simp] theorem finiteLoading_apply
    (a : CoordinateIndex (Fin N) n V Λ → J → ℝ) (i) (j) :
    finiteLoading a i j = a i j := rfl

def hsAdmissionOfConstant (hI : InstanceAdmission I) (noise : ConstantInstanceNoise I) :
    HSInstanceAdmission I where
  toDeterministicAdmission := deterministicAdmissionOfFinite hI
  rows := fun _ ↦ finiteLoading noise.matrix
  coordinate z i j := by rw [noise.constant z]; rfl
  amplitude_lipschitz := by
    intro R hR
    exact ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
  amplitude_growth := by
    refine ⟨‖finiteLoading noise.matrix‖, norm_nonneg _, fun z _ ↦ ?_⟩
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg z])
  activity_amplitude_bounded :=
    ⟨‖finiteLoading noise.matrix‖, fun _ _ i ↦ PiLp.norm_apply_le _ _⟩
  activity_noise_present := hI.activity_noise_present
  relation_noise_present := hI.relation_noise_present
  value_noise_present := hI.value_noise_present
  trace_noise_zero := hI.trace_noise_zero

end
end MindFormal.GroupsWorld
