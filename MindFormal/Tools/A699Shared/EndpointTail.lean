import MindFormal.Tools.AstraCarried.BlankTail
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open AstraCarried
open scoped BigOperators
variable {J : Type*} [Fintype J] {N : ℕ}

/-- Endpoint error for a finite smoothed display at any plateau.
Jumps at or after the read have contributed zero; every earlier jump
is charged. The prepared activity need not be blank. -/
theorem smoothCalendar_plateau_tail {m T gap : ℝ} (hm : 0 < m)
    (cut : J → ℝ) (jump : J → Fin N → ℝ)
    (hc : ∀ j, cut j < T → cut j + gap ≤ T) :
    ‖smoothCalendar 1 (fun j ↦ cut j/m) jump (T/m)-Page.stepSignal cut jump T‖ ≤
      (∑ j, ‖jump j‖)*Real.exp (-(gap/m)) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |(∑ j, smoothJump 1 (cut j/m) (jump j i) (T/m))-
    ∑ j, Page.stepJump (cut j) (jump j i) T| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |smoothJump 1 (cut j/m) (jump j i) (T/m)-Page.stepJump (cut j) (jump j i) T| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖jump j‖*Real.exp (-(gap/m)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : cut j < T
      · have ht : 0 ≤ T/m-cut j/m := sub_nonneg.mpr (div_le_div_of_nonneg_right hj.le hm.le)
        have hex : Real.exp (-(T/m-cut j/m)) ≤ Real.exp (-(gap/m)) := by
          apply Real.exp_le_exp.mpr
          have hh := (div_le_div_iff_of_pos_right hm).mpr (hc j hj)
          rw [add_div] at hh
          linarith
        have he : smoothJump 1 (cut j/m) (jump j i) (T/m)-Page.stepJump (cut j) (jump j i) T =
            -jump j i*Real.exp (-(T/m-cut j/m)) := by
          simp only [smoothJump,Page.stepJump,hj,ite_true,max_eq_left ht,neg_one_mul]
          ring
        rw [he,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (norm_le_pi_norm (jump j) i) hex (Real.exp_pos _).le (norm_nonneg _)
      · have ht : T/m-cut j/m ≤ 0 := sub_nonpos.mpr
          (div_le_div_of_nonneg_right (le_of_not_gt hj) hm.le)
        simp only [smoothJump,Page.stepJump,hj,ite_false,max_eq_right ht,mul_zero,
          Real.exp_zero,sub_self,abs_zero]
        positivity
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem exp_neg_gap_div_le {m gap : ℝ} (hm : 0 < m) (hg : 0 < gap) :
    Real.exp (-(gap/m)) ≤ m/gap := by
  have h := exp_neg_inv_le (div_pos hm hg)
  simpa only [one_div_div,one_mul] using h

end
end MindFormal.A699Shared
