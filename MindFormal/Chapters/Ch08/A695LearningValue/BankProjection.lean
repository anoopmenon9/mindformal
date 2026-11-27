import MindFormal.Chapters.Ch08.A695LearningValue.Settlement

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bankParallel (F : E) : E →L[ℝ] E := (‖F‖ ^ 2)⁻¹ • rankOne ℝ F F

def bankPerpendicular (F : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - bankParallel F

theorem bank_parallel_apply (F v : E) :
    bankParallel F v = (inner ℝ F v / ‖F‖ ^ 2) • F := by
  simp only [bankParallel, smul_apply, rankOne_apply, smul_smul, div_eq_mul_inv, mul_comm]

theorem bank_perpendicular_apply (F v : E) :
    bankPerpendicular F v = v - bankParallel F v := rfl

theorem bank_decomposition (F v : E) : bankParallel F v + bankPerpendicular F v = v := by
  rw [bank_perpendicular_apply]
  abel

theorem bank_parallel_self (F : E) (hF : F ≠ 0) : bankParallel F F = F := by
  rw [bank_parallel_apply, real_inner_self_eq_norm_sq, div_self (by positivity), one_smul]

theorem bank_perpendicular_self (F : E) (hF : F ≠ 0) : bankPerpendicular F F = 0 := by
  rw [bank_perpendicular_apply, bank_parallel_self F hF, sub_self]

theorem bank_perpendicular_orthogonal (F : E) (hF : F ≠ 0) (v : E) :
    inner ℝ F (bankPerpendicular F v) = 0 := by
  rw [bank_perpendicular_apply, bank_parallel_apply, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)), sub_self]

theorem bank_projection_bounds (F : E) (hF : F ≠ 0) (v : E) :
    ‖bankParallel F v‖ ≤ ‖v‖ ∧ ‖bankPerpendicular F v‖ ≤ ‖v‖ := by
  have ho : inner ℝ (bankParallel F v) (bankPerpendicular F v) = 0 := by
    rw [bank_parallel_apply, inner_smul_left, bank_perpendicular_orthogonal F hF, mul_zero]
  have hp := norm_add_sq_real (bankParallel F v) (bankPerpendicular F v)
  rw [bank_decomposition, ho, mul_zero, add_zero] at hp
  constructor <;> nlinarith [norm_nonneg v, norm_nonneg (bankParallel F v),
    norm_nonneg (bankPerpendicular F v), sq_nonneg ‖bankParallel F v‖,
    sq_nonneg ‖bankPerpendicular F v‖]

theorem bank_parallel_norm (F : E) (hF : F ≠ 0) : ‖bankParallel F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa only [one_mul] using (bank_projection_bounds F hF v).1

theorem bank_perpendicular_norm (F : E) (hF : F ≠ 0) : ‖bankPerpendicular F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa only [one_mul] using (bank_projection_bounds F hF v).2

theorem bank_parallel_calibrated (tau Kinf : ℝ) (F : E) (hF : F ≠ 0) :
    bankParallel F (endogenousCalibrated tau Kinf F) = endogenousCalibrated tau Kinf F := by
  simp only [endogenousCalibrated, map_smul, bank_parallel_self F hF]

theorem bank_perpendicular_calibrated (tau Kinf : ℝ) (F : E) (hF : F ≠ 0) :
    bankPerpendicular F (endogenousCalibrated tau Kinf F) = 0 := by
  simp only [endogenousCalibrated, map_smul, bank_perpendicular_self F hF, smul_zero]

theorem bank_defect_ode (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E)
    (hF : F ≠ 0) (ht : tau ≠ 0) (K : ℝ → ℝ) (t : ℝ) :
    (eta * endogenousResidual tau v C D K t) • C t =
      -(eta / tau * inner ℝ F (v t - endogenousCalibrated tau Kinf F)) • F +
        endogenousWriterDefect eta tau Kinf v C D F K t := by
  dsimp only [endogenousWriterDefect, endogenousResidual]
  rw [inner_sub_right, endogenous_calibration tau Kinf F hF]
  match_scalars <;> field_simp [ht]
  ring

theorem bank_parallel_ode (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E)
    (hF : F ≠ 0) (ht : tau ≠ 0) (K : ℝ → ℝ) (t : ℝ) :
    bankParallel F ((eta * endogenousResidual tau v C D K t) • C t) =
      -(eta * ‖F‖ ^ 2 / tau) •
        bankParallel F (v t - endogenousCalibrated tau Kinf F) +
      bankParallel F (endogenousWriterDefect eta tau Kinf v C D F K t) := by
  rw [bank_defect_ode eta tau Kinf v C D F hF ht K t,
    map_add, map_smul, bank_parallel_self F hF]
  have hn : ‖F‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)
  congr 1
  rw [bank_parallel_apply, smul_smul]
  congr 1
  field_simp [hn]

theorem bank_perpendicular_ode (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E)
    (hF : F ≠ 0) (K : ℝ → ℝ) (t : ℝ) :
    bankPerpendicular F (endogenousWriterDefect eta tau Kinf v C D F K t) =
      (eta * endogenousResidual tau v C D K t) • bankPerpendicular F (C t - F) := by
  simp only [endogenousWriterDefect, map_sub, map_smul,
    bank_perpendicular_self F hF, smul_zero, sub_zero, endogenousResidual]

end
end MindFormal.A695LearningValue
