import MindFormal.Tools.A617Judgment.EpisodeCentered
set_option linter.style.header false

/-! The shifted inverse is positive and preserves constants and stationary
weights. These properties follow from the generator signs and row sums. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Generator
variable (G : Generator I)

theorem generator_at_min {v : I → ℝ} {i : I} (hi : ∀ j, v i ≤ v j) :
    0 ≤ (G.Q *ᵥ v) i := by
  have he : (G.Q *ᵥ v) i = ∑ j, G.Q i j*(v j-v i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,G.row_zero,zero_mul,sub_zero]
    rfl
  rw [he]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases h : i = j
  · subst j; simp
  · exact mul_nonneg (G.off_nonneg i j h) (sub_nonneg.mpr (hi j))

theorem generator_at_max {v : I → ℝ} {i : I} (hi : ∀ j, v j ≤ v i) :
    (G.Q *ᵥ v) i ≤ 0 := by
  have hh := G.generator_at_min (v := -v) (i := i) (fun j ↦ neg_le_neg (hi j))
  rw [Matrix.mulVec_neg,Pi.neg_apply] at hh
  linarith

theorem rateSolution_unique {z : ℝ} (hz : 0 < z) {f v : I → ℝ}
    (hv : ∀ i, z * v i - (G.Q *ᵥ v) i = f i) : G.rateSolution z f = v := by
  have he : G.shifted z *ᵥ v = f := by
    ext i
    simpa only [shifted,Matrix.sub_mulVec,Matrix.mulVec_diagonal,Pi.sub_apply] using hv i
  rw [rateSolution,← he,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz)),
    Matrix.one_mulVec]

/-- Inverse positivity is derived, without assuming a stochastic resolvent. -/
theorem rateSolution_nonneg [Nonempty I] {z : ℝ} (hz : 0 < z) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∀ i, 0 ≤ G.rateSolution z f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ (G.rateSolution z f) univ_nonempty
  have hm := G.generator_at_min (fun j ↦ hi j (mem_univ j))
  have he := G.rateSolution_spec hz f i
  have hv : 0 ≤ G.rateSolution z f i := by nlinarith [hf i]
  exact fun j ↦ hv.trans (hi j (mem_univ j))

theorem rateSolution_bounds [Nonempty I] {z B : ℝ} (hz : 0 < z) (f : I → ℝ)
    (hf : ∀ i, |f i| ≤ B) : ∀ i, |G.rateSolution z f i| ≤ B/z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ (G.rateSolution z f) univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (G.rateSolution z f) univ_nonempty
  have hmin := G.generator_at_min (fun k ↦ hi k (mem_univ k))
  have hmax := G.generator_at_max (fun k ↦ hj k (mem_univ k))
  have hei := G.rateSolution_spec hz f i
  have hej := G.rateSolution_spec hz f j
  intro k
  rw [abs_le]
  constructor
  · have hh : -B/z ≤ G.rateSolution z f i := by
      rw [div_le_iff₀ hz]
      nlinarith [(abs_le.mp (hf i)).1]
    simpa only [neg_div] using hh.trans (hi k (mem_univ k))
  · have hh : G.rateSolution z f j ≤ B/z := by
      rw [le_div_iff₀ hz]
      nlinarith [(abs_le.mp (hf j)).2]
    exact (hj k (mem_univ k)).trans hh

theorem resolvent_nonneg [Nonempty I] {z : ℝ} (hz : 0 < z) (i j : I) :
    0 ≤ G.resolvent z i j := by
  have hh := G.rateSolution_nonneg hz (Pi.single j 1)
    (by intro k; simp only [Pi.single_apply]; split_ifs <;> norm_num) i
  have he : G.rateSolution z (Pi.single j 1) i = (G.shifted z)⁻¹ i j := by
    simp [rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [he] at hh
  exact mul_nonneg hz.le hh

theorem resolvent_rows {z : ℝ} (hz : 0 < z) (i : I) :
    ∑ j, G.resolvent z i j = 1 := by
  have hh := congrFun (G.resolvent_one hz) i
  simpa [Matrix.mulVec,dotProduct] using hh

theorem stationary_resolvent (d : I → ℝ) (hd : d ᵥ* G.Q = 0) {z : ℝ}
    (hz : 0 < z) : d ᵥ* G.resolvent z = d := by
  have he : d ᵥ* G.shifted z = z • d := by
    rw [shifted,Matrix.vecMul_sub,hd,sub_zero]
    ext i
    simp [Matrix.vecMul_diagonal,mul_comm]
  have hh := congrArg (fun v : I → ℝ ↦ v ᵥ* (G.shifted z)⁻¹) he
  rw [Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz)),
    Matrix.vecMul_one] at hh
  rw [resolvent,Matrix.vecMul_smul]
  simpa only [Matrix.smul_vecMul] using hh.symm

end Generator
end
end MindFormal.A617Judgment.Episodes
