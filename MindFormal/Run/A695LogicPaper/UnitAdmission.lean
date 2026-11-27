import MindFormal.Run.UnitTransport
import MindFormal.Run.GroupsWorld.FiniteAdmission

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Finite original-source admission for the scalar change of units. The
loading may depend on every admitted argument; no constant-noise corner is
used to transport a supplied experiment. -/
namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

def matrixEval : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J →L[ℝ]
    (CoordinateIndex (Fin N) n V Λ → J → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (lp.evalCLM ℝ (fun _ : J ↦ ℝ) 2 j).comp (PiLp.proj 2 _ i)

omit [Fintype V] [Fintype Λ] [Fintype J] in
@[simp] theorem matrixEval_apply
    (z : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J) (i) (j) :
    matrixEval z i j = z i j := rfl

/-- On a finite original bank, the Hilbert loading controls the ordinary
matrix norm as well. This direction does not discard any source column. -/
theorem finiteAdmission {I : EquationInstance N n V Λ J} (A : HSInstanceAdmission I) :
    InstanceAdmission I where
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
  amplitude_lipschitz := by
    have he : I.amplitude = matrixEval ∘ A.rows := by
      funext z i j
      exact (A.coordinate z i j).symm
    rw [he]
    exact UnitTransport.balls_postcomp A.amplitude_lipschitz matrixEval
  amplitude_growth := by
    have he : I.amplitude = matrixEval ∘ A.rows := by
      funext z i j
      exact (A.coordinate z i j).symm
    rw [he]
    exact UnitTransport.growth_postcomp A.amplitude_growth matrixEval
  activity_amplitude_bounded := by
    obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
    refine ⟨max 0 K, fun z hz i ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (le_max_left 0 K)).mpr
    intro j
    rw [← A.coordinate z _ j]
    exact (lp.norm_apply_le_norm (by norm_num) _ j).trans
      ((hK z hz i).trans (le_max_right 0 K))
  activity_noise_present := A.activity_noise_present
  relation_noise_present := A.relation_noise_present
  value_noise_present := A.value_noise_present
  trace_noise_zero := A.trace_noise_zero

def hilbertDiagonal (a : ℝ) :
    HilbertLoading (CoordinateIndex (Fin N) n V Λ) J →L[ℝ]
      HilbertLoading (CoordinateIndex (Fin N) n V Λ) J :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ UnitTransport.factor a i • PiLp.proj 2 _ i)

omit [Fintype V] [Fintype Λ] [Fintype J] in
@[simp] theorem hilbertDiagonal_apply (a : ℝ)
    (z : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J) (i) (j) :
    hilbertDiagonal a z i j = UnitTransport.factor a i*z i j := rfl

/-- All admission conditions survive the instance map, including a general
state/input/mode dependent full Hilbert loading. -/
def admission {I : EquationInstance N n V Λ J} (A : HSInstanceAdmission I)
    (a : ℝ) (ha : 0 < a) : HSInstanceAdmission (UnitTransport.rescale I a ha) where
  toDeterministicAdmission := deterministicAdmissionOfFinite
    (UnitTransport.admitted (finiteAdmission A) a ha)
  rows := fun z ↦ hilbertDiagonal a (A.rows (UnitTransport.noiseArgument a z))
  coordinate z i j := by
    change UnitTransport.factor a i*A.rows (UnitTransport.noiseArgument a z) i j = _
    rw [A.coordinate]
    rfl
  amplitude_lipschitz := UnitTransport.balls_postcomp
    (UnitTransport.balls_precomp A.amplitude_lipschitz
      (UnitTransport.noiseArgument a) (UnitTransport.noiseArgument_domain a))
    (hilbertDiagonal a)
  amplitude_growth := UnitTransport.growth_postcomp
    (UnitTransport.growth_precomp A.amplitude_growth
      (UnitTransport.noiseArgument a) (UnitTransport.noiseArgument_domain a))
    (hilbertDiagonal a)
  activity_amplitude_bounded := by
    obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
    refine ⟨K, fun z hz i ↦ ?_⟩
    have he : hilbertDiagonal a (A.rows (UnitTransport.noiseArgument a z))
        (.inr (.inl i)) = A.rows (UnitTransport.noiseArgument a z) (.inr (.inl i)) := by
      apply Subtype.ext
      funext j
      simp [UnitTransport.factor]
    rw [he]
    exact hK _ (UnitTransport.noiseArgument_domain a hz) i
  activity_noise_present := (UnitTransport.admitted (finiteAdmission A) a ha).activity_noise_present
  relation_noise_present := (UnitTransport.admitted (finiteAdmission A) a ha).relation_noise_present
  value_noise_present := (UnitTransport.admitted (finiteAdmission A) a ha).value_noise_present
  trace_noise_zero := (UnitTransport.admitted (finiteAdmission A) a ha).trace_noise_zero

omit [Fintype J] in
/-- On the physical domain, the complete original drift has the same
diagonal identity as its solver extension. In particular D4 is unchanged. -/
theorem physical_drift [Finite J] {I : EquationInstance N n V Λ J} (A : HSInstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (s : MindState (Fin N) n V Λ)
    (hs : PhysicalMindState s) (u q : Fin N → ℝ) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) :
    assembledDrift (UnitTransport.rescale I a ha).drift u q (UnitTransport.state a s) =
      UnitTransport.state a (assembledDrift I.drift u q s) := by
  let : Fintype J := Fintype.ofFinite J
  rw [← extendMindData_drift_eq _ u q (UnitTransport.state a s) hu hq
      ((UnitTransport.state_physical a s).mpr hs).2,
    ← extendMindData_drift_eq _ u q s hu hq hs.2]
  exact UnitTransport.drift (finiteAdmission A) a ha u q s

end
end MindFormal.A695LogicPaper.Units
