import MindFormal.Example.Coholding.Primitives
set_option linter.style.header false

/-! The same finite CT1 mind with independently chosen positive
amplitudes on every original scalar source. Only primitive noise data
change; all drift coefficients, native reads and the plain start persist. -/
namespace MindFormal.CoholdingExample
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open AccessibleOutcome

def anisotropicMatrix {N : ℕ} (s : Sources N → ℝ)
    (c : CoordinateIndex (Fin N) 1 Unit Unit) (j : Sources N) : ℝ :=
  (rationalLoading c j : ℝ) * s j

def anisotropicMind (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    EquationInstance N 1 Unit Unit (Sources N) :=
  { mind N P 1 with amplitude := fun _ ↦ anisotropicMatrix s }

/-- Complete admission for arbitrary unequal positive real amplitudes.
All non-noise fields are proved by the already admitted identical drift
and reads; no behavioral or state-path certificate is an admission field. -/
theorem anisotropic_admission (N : ℕ) (P : Parameters) (s : Sources N → ℝ)
    (hs : ∀ j, 0 < s j) : InstanceAdmission (anisotropicMind N P s) := by
  let A := admission N P (show (0 : ℝ) < 1 by norm_num)
  refine {
    value_dimension := A.value_dimension
    horizon_positive := A.horizon_positive
    horizon_distinct := A.horizon_distinct
    rate_positive := A.rate_positive
    rate_distinct := A.rate_distinct
    learning_positive := A.learning_positive
    binding_positive := A.binding_positive
    binding_lt_one := A.binding_lt_one
    awareness_nonnegative := A.awareness_nonnegative
    pause_positive := A.pause_positive
    primary_sensed := A.primary_sensed
    regular := A.regular
    drive_bounded_lipschitz := A.drive_bounded_lipschitz
    presence_differentiable := A.presence_differentiable
    presence_derivative_lipschitz := A.presence_derivative_lipschitz
    transform_bounded_lipschitz := A.transform_bounded_lipschitz
    response_bounded_lipschitz := A.response_bounded_lipschitz
    attention_bounded_lipschitz := A.attention_bounded_lipschitz
    output_bounded_lipschitz := A.output_bounded_lipschitz
    transform_growth := A.transform_growth
    residue_growth := A.residue_growth
    presence_growth := A.presence_growth
    delivery_lipschitz := A.delivery_lipschitz
    delivery_growth := A.delivery_growth
    attention_lipschitz := A.attention_lipschitz
    output_lipschitz := A.output_lipschitz
    attention_growth := A.attention_growth
    output_growth := A.output_growth
    drive_nonnegative := A.drive_nonnegative
    drive_input_monotone := A.drive_input_monotone
    drive_attended := A.drive_attended
    drive_magnitude_monotone := A.drive_magnitude_monotone
    drive_magnitude_bounded := A.drive_magnitude_bounded
    drive_zero := A.drive_zero
    presence_nonnegative := A.presence_nonnegative
    presence_monotone := A.presence_monotone
    presence_zero := A.presence_zero
    gain_positive := A.gain_positive
    gain_monotone := A.gain_monotone
    delivery_nonnegative := A.delivery_nonnegative
    delivery_zero := A.delivery_zero
    response_zero := A.response_zero
    response_monotone := A.response_monotone
    attention_activity_monotone := A.attention_activity_monotone
    attention_value_monotone := A.attention_value_monotone
    output_activity_monotone := A.output_activity_monotone
    output_value_monotone := A.output_value_monotone
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := ?_
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · refine ⟨‖anisotropicMatrix s‖, norm_nonneg _, ?_⟩
    intro z _
    change ‖anisotropicMatrix s‖ ≤ ‖anisotropicMatrix s‖ * (1 + ‖z‖)
    nlinarith [mul_nonneg (norm_nonneg (anisotropicMatrix s)) (norm_nonneg z)]
  · refine ⟨‖anisotropicMatrix s‖, ?_⟩
    intro z _ i
    exact norm_le_pi_norm (anisotropicMatrix s) (.inr (.inl i))
  · intro z _ i hz
    have h := congrFun hz (.inr (.inl i))
    simp only [anisotropicMind, anisotropicMatrix, rationalLoading, ↓reduceIte,
      Rat.cast_one, one_mul, Pi.zero_apply] at h
    exact (hs _).ne' h
  · intro z _ i j hz
    have h := congrFun hz (.inl (i, j))
    simp only [anisotropicMind, anisotropicMatrix, rationalLoading, ↓reduceIte,
      Rat.cast_one, one_mul, Pi.zero_apply] at h
    exact (hs _).ne' h
  · intro z _ i t hz
    have h := congrFun (congrFun hz 0) (.inr (.inr (i, 0, t)))
    simp only [anisotropicMind, anisotropicMatrix, rationalLoading, ↓reduceIte,
      Rat.cast_one, one_mul, Pi.zero_apply] at h
    exact (hs _).ne' h
  · intro z i l j
    simp only [anisotropicMind, anisotropicMatrix, rationalLoading, Rat.cast_zero, zero_mul]

def anisotropicNoise (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    ConstantInstanceNoise (anisotropicMind N P s) := ⟨anisotropicMatrix s, fun _ ↦ rfl⟩

def anisotropicLoading (N : ℕ) (s : Sources N → ℝ) (hs : ∀ j, 0 < s j) :
    (Sources N → ℝ) ≃L[ℝ] (Sources N → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun j ↦
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (s j) (hs j).ne')

theorem anisotropicLoading_apply (N : ℕ) (s : Sources N → ℝ) (hs : ∀ j, 0 < s j)
    (v : Sources N → ℝ) (j : Sources N) : anisotropicLoading N s hs v j = s j * v j := by
  simp only [anisotropicLoading, ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  exact mul_comm _ _

theorem anisotropic_loading_eq (N : ℕ) (P : Parameters) (s : Sources N → ℝ)
    (hs : ∀ j, 0 < s j) (v : Sources N → ℝ) (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    (∑ j, (anisotropicNoise N P s).matrix c j * v j) =
      fullLoading (Λ := Unit) (anisotropicLoading N s hs) v c := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [anisotropicNoise, anisotropicMatrix, rationalLoading, fullLoading, noisyInclusion,
      anisotropicLoading_apply, apply_ite, ite_mul]

theorem anisotropic_drift (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    canonicalPresenceData (anisotropicMind N P s).drift = coefficients N P 1 := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

def anisotropicWorld (N : ℕ) (P : Parameters) (s : Sources N → ℝ)
    (G : EquationGround Ω (Sources N)) (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) :
    ConstructedWorld (anisotropicMind N P s) G where
  world := fun _ _ _ ↦ U
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨‖U‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ hU i
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- A native original-ground setting with arbitrary positive individual
amplitudes and all relation/value innovations present, built from finite
primitive data. The world supplies no acquisition or native record. -/
def anisotropicSetting (H : ℝ≥0) (N : ℕ) (P : Parameters)
    (s : Sources N → ℝ) (hs : ∀ j, 0 < s j)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) : ConstantSetting H Ω N 1 Unit Unit where
  mind := anisotropicMind N P s
  admission := anisotropic_admission N P s hs
  noise := anisotropicNoise N P s
  ground := G
  complete := hG
  world := anisotropicWorld N P s G U hU
  start := start N
  input := fun _ ↦ U
  measurable_input := measurable_const
  inputBound := ‖U‖
  bound_nonneg := norm_nonneg _
  bounded_input := fun _ _ ↦ le_rfl
  nonnegative_input := fun _ _ i ↦ hU i
  empty_input := Filter.Eventually.of_forall fun _ _ _ ↦ rfl
  loading := anisotropicLoading N s hs
  loading_eq := anisotropic_loading_eq N P s hs

end
end MindFormal.CoholdingExample
