import MindFormal.Example.RetellingSeparation.Regularity
set_option linter.style.header false

/-! Complete admission for S2 at every finite positive original noise
amplitude. No behavioral success, enclosure or prepared exposure is assumed. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set
open scoped NNReal

theorem admission {s : ℝ} (hs : 0 < s) : InstanceAdmission (mind s) := by
  have h := data.admission data_admissible hs
  refine { h with
    regular := primitive_regular s
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_locallyLipschitz _
    presence_differentiable := fun r _ ↦ (presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular
    residue_growth := ?_
    presence_growth := ?_
    drive_nonnegative := ?_
    drive_input_monotone := fun q _ v ↦ (drive_input_mono q v).monotoneOn _
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := ?_
    presence_nonnegative := fun r _ ↦ (presence_bounds r).1
    presence_monotone := presence_monotone.monotoneOn _
    presence_zero := presence_zero_plateau 0 (by norm_num)
    gain_positive := fun z _ ↦ lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (gain_bounds z).1
    gain_monotone := gain_mono }
  · refine ⟨1, by norm_num, fun r _ ↦ ?_⟩
    change ‖(-1 : ℝ)‖ ≤ 1*(1+‖r‖)
    simp
  · refine ⟨1, by norm_num, fun r _ ↦ ?_⟩
    change ‖presence r‖ ≤ 1*(1+‖r‖)
    rw [Real.norm_eq_abs, abs_of_nonneg (presence_bounds r).1]
    have hb := (presence_bounds r).2
    nlinarith [norm_nonneg r]
  · intro u hu q hq v
    have hq' : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    exact (add_nonneg hu hq').trans (drive_bounds hu hq' v).1
  · intro u hu q hq v w hvw
    have hq' : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    exact drive_magnitude_mono hu hq' v w hvw
  · intro u hu q hq v b t
    have hq' : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    refine ⟨(11/10)*(u+q), fun r ↦ ?_⟩
    dsimp only [mind]
    rw [abs_of_nonneg ((add_nonneg hu hq').trans (drive_bounds hu hq' _).1)]
    exact (drive_bounds hu hq' _).2
  · intro v
    simp [mind, drive]

theorem physical_regular (s : ℝ) : PhysicalCoefficientRegularity (mind s).drift := by
  exact canonicalPresence_regular_of_primitives (mind s).drift
    (primitive_regular s) presence_derivative_regular

end
end MindFormal.RetellingSeparation
