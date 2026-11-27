import MindFormal.Tools.A617Judgment.ShareBranch
set_option linter.style.header false

namespace MindFormal.A617Judgment.ShareTaylor
noncomputable section
open scoped BigOperators
variable {N : ℕ}

theorem share_difference {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (z w : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, |w i - z i| ≤ D) (i : Fin N) :
    |w i/total σ w-z i/total σ z| ≤ ((N : ℝ)+1)*D/σ := by
  have hP : 0 < total σ z := hσ.trans_le (total_ge hz)
  have hQ : 0 < total σ w := hσ.trans_le (total_ge hw)
  have he : w i/total σ w-z i/total σ z =
      ((w i-z i)-z i/total σ z*(∑ j, (w j-z j)))/total σ w := by
    have hsum : total σ w=total σ z+∑ j, (w j-z j) := by
      simp only [total,Finset.sum_sub_distrib]
      ring
    field_simp [ne_of_gt hP,ne_of_gt hQ]
    rw [hsum]
    ring
  have hratio : 0 ≤ z i/total σ z := div_nonneg (hz i) hP.le
  have hratio1 : z i/total σ z ≤ 1 := (div_le_one hP).mpr (total_coord hσ hz i)
  have hsum := sum_bound (w-z) hd
  have hnum : |w i-z i-z i/total σ z*(∑ j, (w j-z j))| ≤ ((N : ℝ)+1)*D := by
    calc
      _ ≤ |w i-z i|+|z i/total σ z*(∑ j, (w j-z j))| := abs_sub _ _
      _ = |w i-z i|+(z i/total σ z)*|∑ j, (w j-z j)| := by
        rw [abs_mul,abs_of_nonneg hratio]
      _ ≤ D+1*((N : ℝ)*D) := add_le_add (hd i)
        (mul_le_mul hratio1 hsum (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [he,abs_div,abs_of_pos hQ]
  exact (div_le_div_of_nonneg_right hnum hQ.le).trans
    (div_le_div_of_nonneg_left (by positivity) hσ (total_ge hw))

theorem branch_difference {σ g D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (a : Fin N → Bool) (z w : Fin N → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, |w i - z i| ≤ D) :
    ‖branchTarget σ g a w-branchTarget σ g a z‖ ≤ ((N : ℝ)+1)*D/σ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_cases ha : a i
  · convert share_difference hσ hD z w hz hw hd i using 1
    dsimp [branchTarget]
    simp only [ha,ite_true]
    congr 1
    ring
  · simp? [branchTarget,ha]
    positivity

theorem matrix_bound {M : ℝ} (hM : 0 ≤ M) (W : Matrix (Fin N) (Fin N) ℝ)
    (hrow : ∀ i, ∑ j, |W i j| ≤ M) (v : Fin N → ℝ) : ‖W.mulVecLin v‖ ≤ M*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |∑ j, W i j*v j| ≤ _
  calc
    _ ≤ ∑ j, |W i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |W i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

end
end MindFormal.A617Judgment.ShareTaylor
