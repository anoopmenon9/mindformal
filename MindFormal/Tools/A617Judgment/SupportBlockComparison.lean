import MindFormal.Tools.A617Judgment.SupportBlockOccupation
import MindFormal.Tools.A617Judgment.SupportComparison
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- S17 with a nonlinear actual drift and a computed full averaged bank.
All centered coefficients are charged against that moving bank. -/
theorem full_block_comparison (A : Matrix I I ℝ) (b : I → ℝ)
    {T S L G Jb bn : ℝ} (hT : 0 ≤ T) (hS : S ∈ Icc 0 T) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hJb : 0 ≤ Jb) (hbn : 0 ≤ bn)
    (y F Fb n : ℝ → I → ℝ) (M : ℝ → Matrix I I ℝ) (J : Matrix I I ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hy : Continuous y)
    (hiF : IntervalIntegrable F volume 0 T)
    (hiFb : IntervalIntegrable Fb volume 0 T)
    (hiMv : IntervalIntegrable (fun s ↦ M s *ᵥ matrixLearningCoordinates A 1 b s) volume 0 T)
    (hic : ∀ i j, IntervalIntegrable (fun s ↦ M s i j - A i j) volume 0 T)
    (hw : ∀ t ∈ Icc 0 T, y t = (∫ s in 0..t, F s) + n t)
    (hloc : ∀ t ∈ Icc 0 S,
      ‖F t - (Fb t - M t *ᵥ matrixLearningCoordinates A 1 b t)‖ ≤
        L * ‖y t - matrixLearningCoordinates A 1 b t‖ + G)
    (hpF : ∀ t ∈ Icc 0 T, ‖∫ s in 0..t, Fb s - b‖ ≤ Jb)
    (hpM : ∀ t ∈ Icc 0 T, ∀ i j, |∫ s in 0..t, M s i j - A i j| ≤ J i j)
    (hn : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ bn) :
    ∀ t ∈ Icc 0 S,‖y t-matrixLearningCoordinates A 1 b t‖ ≤
      (T*G+Jb+rowBound J*weightedCeiling A b T+bn)*Real.exp (L*T) := by
  let v := matrixLearningCoordinates A 1 b
  let f := fun s ↦ F s-(Fb s-M s *ᵥ v s)
  let r := fun t ↦ (∫ s in 0..t,Fb s-b)-(∫ s in 0..t,(M s-A) *ᵥ v s)
  have hv : Continuous v := matrixLearningCoordinates_continuous A 1 b
  have hiAv : IntervalIntegrable (fun s ↦ A *ᵥ v s) volume 0 T :=
    matrix_product_integrable (fun _ ↦ A) v (fun _ _ ↦ continuousOn_const)
      (fun i ↦ ((continuous_apply i).comp hv).continuousOn)
  have hmd : (fun s ↦ (M s-A) *ᵥ v s)=(fun s ↦ M s *ᵥ v s-A *ᵥ v s) := by
    funext s i
    simp only [Matrix.mulVec,dotProduct,Matrix.sub_apply,Pi.sub_apply,sub_mul,
      Finset.sum_sub_distrib]
  have hir : IntervalIntegrable (fun s ↦ (M s-A) *ᵥ v s) volume 0 T := by
    rw [hmd]
    exact hiMv.sub hiAv
  have hrem (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖r t‖ ≤ Jb+rowBound J*weightedCeiling A b T :=
    (norm_sub_le _ _).trans (add_le_add (hpF t ht)
      (matrix_centered_weighted_bound A b hT (fun s ↦ M s-A) J hJ hic hpM ht))
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : y t-v t=(∫ s in 0..t,f s)+r t+n t := by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    have hF := hiF.mono_set hsub
    have hFb := hiFb.mono_set hsub
    have hMv := hiMv.mono_set hsub
    have hAv := hiAv.mono_set hsub
    have hvint : v t=(∫ s in 0..t,b-A *ᵥ v s) := by
      simpa only [one_smul] using matrixLearningCoordinates_integral A 1 b t
    rw [hw t ht,hvint]
    dsimp only [f,r]
    rw [hmd]
    rw [intervalIntegral.integral_sub hF (hFb.sub hMv),
      intervalIntegral.integral_sub hFb hMv,
      intervalIntegral.integral_sub hFb intervalIntegrable_const,
      intervalIntegral.integral_sub hMv hAv,
      intervalIntegral.integral_sub intervalIntegrable_const hAv]
    abel
  have hsubS : uIcc 0 S ⊆ uIcc 0 T := by
    rw [uIcc_of_le hS.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl hS.2
  have he := nonlinear_acquisition_comparison hS.1 hL hG
    (add_nonneg hJb (mul_nonneg (rowBound_nonneg J) (weightedCeiling_nonneg A b hT))) hbn
    (fun t ↦ y t-v t) f r n (hy.sub hv)
    ((hiF.sub (hiFb.sub hiMv)).mono_set hsubS) hloc
    (fun t ht ↦ hrem t ⟨ht.1,ht.2.trans hS.2⟩)
    (fun t ht ↦ hn t ⟨ht.1,ht.2.trans hS.2⟩)
    (fun t ht ↦ heq t ⟨ht.1,ht.2.trans hS.2⟩)
  intro t ht
  have hex : Real.exp (L*t) ≤ Real.exp (L*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hS.2) hL)
  exact (he t ht).trans (by
    have hcoef : 0 ≤ T*G+(Jb+rowBound J*weightedCeiling A b T)+bn :=
      add_nonneg (add_nonneg (mul_nonneg hT hG)
        (add_nonneg hJb (mul_nonneg (rowBound_nonneg J) (weightedCeiling_nonneg A b hT)))) hbn
    have hbase : S*G+(Jb+rowBound J*weightedCeiling A b T)+bn ≤
        T*G+(Jb+rowBound J*weightedCeiling A b T)+bn := by
      have hh := mul_le_mul_of_nonneg_right hS.2 hG
      linarith
    exact (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le).trans
      (by simpa only [add_assoc] using mul_le_mul_of_nonneg_left hex hcoef))

end
end MindFormal.A617Judgment.SupportLearning
