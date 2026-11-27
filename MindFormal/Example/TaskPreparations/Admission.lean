import MindFormal.Example.TaskPreparations.Primitives
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.1: replace only the rational language's drive and gain by the printed
functions. Every remaining admission field comes from the original builder. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ} {J : Type}

/-- The original EquationInstance, with MT18.1's exact nonlinear primitives. -/
def mind (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible) :=
  { D.toInstance hD (tiny ^ 2) with
    drive := drive
    gain := PageFamily.gain tiny }

/-- Primitive regularity is derived from the source functions; no native
trajectory, coefficient certificate or outcome is supplied. -/
theorem regular [Finite J] (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible) :
    PresenceIndependentRegularity (mind D hD).drift := by
  let : Fintype J := Fintype.ofFinite J
  have h := (D.admission hD (sq_pos_of_pos tiny_pos)).regular
  refine { h with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch_local q) _
    gain := PageFamily.gain_regular tiny
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨1 + 3 * tiny, by linarith [tiny_pos], fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hu hq v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v, tiny_pos]
  · refine ⟨2 * tiny, by linarith [tiny_pos], fun z hz ↦ ?_⟩
    have hb := gain_bounds z hz
    change |PageFamily.gain tiny z| ≤ _
    rw [abs_of_pos (tiny_pos.trans_le hb.1)]
    exact hb.2.le

/-- Complete C1--C3 admission for the exact source drive and gain, with
the declared positive loading, primitive signs, clocks, reads and value rates. -/
theorem admission [Fintype J] (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible) :
    InstanceAdmission (mind D hD) := by
  have h := D.admission hD (sq_pos_of_pos tiny_pos)
  refine { h with
    regular := regular D hD
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_local _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w hvw ↦ drive_magnitude_mono hu q v w hvw
    drive_magnitude_bounded := ?_
    drive_zero := ?_
    gain_positive := fun z hz ↦ tiny_pos.trans_le (gain_bounds z hz).1
    gain_monotone := PageFamily.gain_mono tiny_pos.le }
  · intro q _ v u _ w _ huw
    change drive u q v ≤ drive w q v
    unfold drive
    exact add_le_add (mul_le_mul_of_nonneg_right huw (by linarith [(factor_bounds v).1]))
      le_rfl
  · intro u _ v
    change drive u 0 v < drive u 1 v
    simp only [drive, mul_zero, add_zero, mul_one]
    linarith [tiny_pos]
  · intro u hu q hq v b t
    have hall (w : Values) : |drive u q w| ≤ (1 + 2 * tiny) * u + tiny := by
      have hb := drive_bounds hu hq w
      exact abs_le.mpr ⟨by linarith [hb.1, hb.2], hb.2⟩
    exact ⟨(1 + 2 * tiny) * u + tiny, fun _ ↦ hall _⟩
  · intro v
    simp [mind, drive]

/-- The actual nonlinear gain changes with surprise; it is never held in the witness. -/
theorem gain_moves (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible) :
    (mind D hD).gain 0 < (mind D hD).gain (fun _ _ ↦ 1) :=
  PageFamily.gain_nonconstant tiny_pos

end
end MindFormal.TaskPreparations
