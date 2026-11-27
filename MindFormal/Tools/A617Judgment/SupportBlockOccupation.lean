import MindFormal.Tools.A617Judgment.SupportOccupation
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem referenceCeiling_mono (A : Matrix I I ℝ) (b : I → ℝ) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) : referenceCeiling A b t ≤ referenceCeiling A b T := by
  classical
  unfold referenceCeiling
  exact mul_le_mul (mul_le_mul_of_nonneg_right htT (norm_nonneg b))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (rowBound_nonneg A)))
    (Real.exp_pos _).le (mul_nonneg (ht.trans htT) (norm_nonneg b))

def variationCeiling (A : Matrix I I ℝ) (b : I → ℝ) (T : ℝ) : ℝ :=
  T*(‖b‖+rowBound A*referenceCeiling A b T)

def weightedCeiling (A : Matrix I I ℝ) (b : I → ℝ) (T : ℝ) : ℝ :=
  referenceCeiling A b T+variationCeiling A b T

omit [DecidableEq I] in
theorem variationCeiling_nonneg (A : Matrix I I ℝ) (b : I → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ variationCeiling A b T := by
  classical
  exact
  mul_nonneg hT (add_nonneg (norm_nonneg b)
    (mul_nonneg (rowBound_nonneg A) (referenceCeiling_nonneg A b hT)))

omit [DecidableEq I] in
theorem weightedCeiling_nonneg (A : Matrix I I ℝ) (b : I → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ weightedCeiling A b T := by
  classical
  exact
  add_nonneg (referenceCeiling_nonneg A b hT) (variationCeiling_nonneg A b hT)

theorem reference_prefix_variation (A : Matrix I I ℝ) (b : I → ℝ) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (i : I) :
    (∫ s in 0..t,|deriv (fun a ↦ matrixLearningCoordinates A 1 b a i) s|) ≤
      variationCeiling A b T := by
  apply (reference_variation_le A b ht i).trans
  exact mul_le_mul htT (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (referenceCeiling_mono A b ht htT) (rowBound_nonneg A)))
    (add_nonneg (norm_nonneg b) (mul_nonneg (rowBound_nonneg A)
      (referenceCeiling_nonneg A b ht))) (ht.trans htT)

/-- The whole coefficient matrix is charged in its induced row norm,
using the separate endpoint and total variation allowance printed in S17. -/
theorem matrix_centered_weighted_bound (A : Matrix I I ℝ) (b : I → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ → Matrix I I ℝ) (J : Matrix I I ℝ)
    (hJ : ∀ i j, 0 ≤ J i j)
    (hc : ∀ i j, IntervalIntegrable (fun s ↦ c s i j) volume 0 T)
    (hp : ∀ t ∈ Icc 0 T, ∀ i j, |∫ s in 0..t, c s i j| ≤ J i j)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∫ s in 0..t,c s *ᵥ matrixLearningCoordinates A 1 b s‖ ≤
      rowBound J*weightedCeiling A b T := by
  let v := matrixLearningCoordinates A 1 b
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have hv : Continuous v := matrixLearningCoordinates_continuous A 1 b
  have hprod (i j : I) : IntervalIntegrable (fun s ↦ c s i j*v s j) volume 0 t :=
    ((hc i j).mono_set hsub).mul_continuousOn ((continuous_apply j).comp hv).continuousOn
  have hi : IntervalIntegrable (fun s ↦ c s *ᵥ v s) volume 0 t := by
    apply intervalIntegrable_of_eval
    intro i
    convert (IntervalIntegrable.sum Finset.univ (fun j _ ↦ hprod i j)) using 1
    funext s
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (rowBound_nonneg J) (weightedCeiling_nonneg A b hT))).mpr
  intro i
  rw [intervalIntegral_eval hi,Real.norm_eq_abs]
  change |∫ s in 0..t,∑ j,c s i j*v s j| ≤ _
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hprod i j)]
  calc
    _ ≤ ∑ j,|∫ s in 0..t,c s i j*v s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,J i j*weightedCeiling A b T := by
      apply Finset.sum_le_sum
      intro j hj
      have hcoord : |v t j| ≤ ‖v t‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v t) j
      have hvj : |v t j| ≤ referenceCeiling A b T :=
        hcoord.trans (reference_norm_le A b hT t ht)
      exact cumulative_mul_variation_bound ht.1 (hJ i j) (fun s ↦ c s i j) (fun s ↦ v s j)
        ((hc i j).mono_set hsub) (matrixLearningCoordinates_ac A 1 b t j)
        (fun a ha ↦ hp a ⟨ha.1,ha.2.trans ht.2⟩ i j)
        hvj
        (reference_prefix_variation A b ht.1 ht.2 j)
    _ = (∑ j,J i j)*weightedCeiling A b T := (Finset.sum_mul _ _ _).symm
    _ ≤ rowBound J*weightedCeiling A b T := mul_le_mul_of_nonneg_right
      (by
        calc
          (∑ j,J i j) = ∑ j,|J i j| := Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hJ i j)).symm
          _ ≤ rowBound J := rowBound_apply J i)
      (weightedCeiling_nonneg A b hT)

end
end MindFormal.A617Judgment.SupportLearning
