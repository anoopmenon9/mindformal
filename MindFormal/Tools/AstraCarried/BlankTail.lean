import MindFormal.Tools.AstraCarried.Display

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open scoped BigOperators
variable {J : Type*} [Fintype J] {N : ℕ}

theorem Display.total_jump_zero (D : Display J N) : ∑ j, D.jump j = 0 := by
  ext i
  simp [Display.jump, Fintype.sum_prod_type]

theorem exp_neg_inv_le {m : ℝ} (hm : 0 < m) : Real.exp (-(1 / m)) ≤ m := by
  rw [Real.exp_neg]
  have hh := Real.add_one_le_exp (1 / m)
  have he : 1 / m ≤ Real.exp (1 / m) := by linarith
  rw [← one_div (Real.exp (1 / m))]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by
    have hp := mul_le_mul_of_nonneg_left he hm.le
    rw [mul_one_div_cancel hm.ne'] at hp
    simpa only [mul_comm] using hp)

/-- The final physical blank has its actual duration. All earlier
display jumps contribute to the residual cue bound; there is no reset. -/
theorem smoothCalendar_blank_tail {m T gap : ℝ} (hm : 0 < m) (hg : 0 ≤ gap)
    (cut : J → ℝ) (jump : J → Fin N → ℝ)
    (hc : ∀ j, cut j + gap ≤ T) (hz : ∑ j, jump j = 0) :
    ‖smoothCalendar 1 (fun j ↦ cut j / m) jump (T / m)‖ ≤
      (∑ j, ‖jump j‖) * Real.exp (-(gap / m)) := by
  have hB : 0 ≤ (∑ j, ‖jump j‖) * Real.exp (-(gap / m)) := by positivity
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  have hz' : ∑ j, jump j i = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hz i
  have hdiff (j : J) : 0 ≤ T / m - cut j / m := by
    have hh : cut j ≤ T := by linarith [hc j]
    exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hm).mpr hh)
  have hex (j : J) : Real.exp (-(T / m - cut j / m)) ≤ Real.exp (-(gap / m)) := by
    apply Real.exp_le_exp.mpr
    have hh := (div_le_div_iff_of_pos_right hm).mpr (hc j)
    rw [add_div] at hh
    linarith
  change |smoothCalendar 1 (fun j ↦ cut j / m) jump (T / m) i| ≤ _
  have he : smoothCalendar 1 (fun j ↦ cut j / m) jump (T / m) i =
      -(∑ j, jump j i * Real.exp (-(T / m - cut j / m))) := by
    simp only [smoothCalendar, smoothJump, max_eq_left (hdiff _), neg_one_mul,
      mul_sub, mul_one, Finset.sum_sub_distrib, hz', zero_sub]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  rw [he, abs_neg]
  calc
    _ ≤ ∑ j, |jump j i * Real.exp (-(T / m - cut j / m))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖jump j‖ * Real.exp (-(gap / m)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (norm_le_pi_norm (jump j) i) (hex j)
        (Real.exp_pos _).le (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

end
end MindFormal.AstraCarried
