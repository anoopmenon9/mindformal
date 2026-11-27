import MindFormal.Example.UnconfinedLearning.ReadRegularity
set_option linter.style.header false

/-! Admission of the exact ST6/ST13 coefficient family for every ε>0.
The auxiliary PageFamily object supplies only already proved primitive
fields at definitionally identical formulas; no run or behavioral theorem
is imported from that family. All modified fields are rederived below. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The source delivery sends the singleton primary input to both kinds. -/
def deliveryLinear : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

/-- The source response copies the first error into both live value writers. -/
def responseLinear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

/-- Auxiliary admitted primitives whose unchanged fields agree with ST6.
Its drive, gain, response and reads are not used for ST13. -/
def primitiveParameters (ε : ℝ) (hε : 0 < ε) : PageFamily.Parameters 1 where
  activity := (mind ε).activity
  a := 1
  m := 1
  s := ε
  rate := 1
  β := 1/2
  awareness := 0
  attention := 1
  action := 0
  pause := (mind ε).pause
  outputs := fun _ ↦ true
  saturated := true
  κ := deliveryLinear
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := hε
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := le_rfl
  attention_nonneg := by norm_num
  action_nonneg := le_rfl
  pause_pos := by intro c; cases c <;> norm_num [mind]
  κ_nonnegative := fun u hu _ ↦ hu 0

/-- C1 and the physical presence derivative for the precise source drift.
The bounded drive and gain estimates hold for all moving signed value banks. -/
theorem primitive_regular (ε : ℝ) (hε : 0 < ε) :
    PresenceIndependentRegularity (mind ε).drift := by
  let h := PageFamily.regular (primitiveParameters ε hε)
  refine { h with
    transform := (show ContDiff ℝ 1 transform.ψ from
      transform_smooth.of_le (by simp)).locallyLipschitz
    drive := fun q _ ↦ drive_branch_regular q
    residue := fun _ _ ↦ ⟨1, (PageFamily.presence_lipschitz true).mono inter_subset_left⟩
    response := responseLinear.toContinuousLinearMap.lipschitzWith.locallyLipschitz
    gain := gain_regular
    drive_growth := ?_
    response_growth := ?_
    gain_bound := ?_ }
  · refine ⟨3, by norm_num, fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hu hq v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg hb.1]
    nlinarith [norm_nonneg v]
  · refine ⟨1, by norm_num, fun z ↦ ?_⟩
    have hp : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
    change ‖fun _ : Fin 2 ↦ z 0‖ ≤ 1*(1+‖z‖)
    rw [pi_norm_const, Real.norm_eq_abs]
    linarith
  · refine ⟨3/2, by norm_num, fun z _ ↦ ?_⟩
    have hb := gain_bounds z
    change |gain z| ≤ _
    rw [abs_of_nonneg (by linarith : 0 ≤ gain z)]
    exact hb.2.le

/-- 19.50 ST6/ST13: every admission field, including the actual canonical
presence derivative and positive independent activity/relation/value rows,
is derived for ε>0. No admission, solved path, world or clock is assumed. -/
theorem admission (ε : ℝ) (hε : 0 < ε) : InstanceAdmission (mind ε) := by
  let h := PageFamily.admission (primitiveParameters ε hε)
  have ht : LocallyLipschitz transform.ψ :=
    (show ContDiff ℝ 1 transform.ψ from transform_smooth.of_le (by simp)).locallyLipschitz
  refine { h with
    learning_positive := by intro b; fin_cases b <;> norm_num [mind]
    regular := primitive_regular ε hε
    drive_bounded_lipschitz := drive_regular
    transform_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz ht _
    response_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      responseLinear.toContinuousLinearMap.lipschitzWith.locallyLipschitz _
    attention_bounded_lipschitz := fun R _ ↦ attention_bounded R
    output_bounded_lipschitz := fun R _ ↦ output_bounded R
    transform_growth := ⟨1, by norm_num, fun z _ ↦
      (transform_linear_bound z).trans (by simp)⟩
    residue_growth := PageFamily.presence_growth true
    attention_lipschitz := attention_ambient_lipschitz.locallyLipschitz.comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_lipschitz := output_ambient_lipschitz.locallyLipschitz.comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    attention_growth := attention_growth
    output_growth := output_growth
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := fun u hu q hq v w hw ↦ drive_magnitude_mono hu hq v w hw
    drive_magnitude_bounded := fun u hu q hq v b t ↦ ⟨3, fun r ↦ by
      simp only [mind]
      exact abs_le.mpr ⟨le_trans (by norm_num : -(3:ℝ) ≤ 0)
        (drive_bounds hu hq _).1, (drive_bounds hu hq _).2⟩⟩
    drive_zero := fun v ↦ by simp [mind, drive]
    gain_positive := fun z _ ↦ lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (gain_bounds z).1
    gain_monotone := gain_monotone
    response_monotone := ?_
    attention_activity_monotone := fun v x y hxy ↦ add_le_add hxy le_rfl
    attention_value_monotone := attention_value_monotone
    output_activity_monotone := fun _ _ _ _ ↦ le_rfl
    output_value_monotone := output_value_monotone }
  intro b j
  left
  intro v r s hrs
  by_cases hj : (0 : Fin 2) = j
  · subst j
    simpa [mind] using hrs
  · simp [mind, Function.update_of_ne hj]

/-- The canonical physical regularity is obtained from the proved admission
and its actual within-orthant presence derivative, not an independent gradient. -/
theorem physical_regular (ε : ℝ) (hε : 0 < ε) :
    PhysicalCoefficientRegularity (mind ε).drift := by
  exact canonicalPresence_regular_of_primitives (mind ε).drift
    (admission ε hε).regular (admission ε hε).presence_derivative_lipschitz

end
end MindFormal.UnconfinedLearning
