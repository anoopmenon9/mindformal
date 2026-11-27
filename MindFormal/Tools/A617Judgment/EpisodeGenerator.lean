import Mathlib
set_option linter.style.header false

/-! Finite row generators for the source episode world. Positive resolvents
are constructed by matrix inversion, with invertibility proved from the
primitive off-diagonal signs and zero row sums. No acquisition or Poisson
solution is a parameter. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Generator (I : Type*) [Fintype I] [DecidableEq I] where
  Q : Matrix I I ℝ
  off_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  row_zero : ∀ i, ∑ j, Q i j = 0

namespace Generator
variable (G : Generator I)

theorem off_sum (i : I) : ∑ j ∈ univ.erase i, G.Q i j = -G.Q i i := by
  have hh := Finset.sum_erase_add (s:=univ) (f:=fun j ↦ G.Q i j) (mem_univ i)
  rw [G.row_zero] at hh
  linarith

theorem diag_nonpos (i : I) : G.Q i i ≤ 0 := by
  have hh : 0 ≤ ∑ j ∈ univ.erase i, G.Q i j :=
    Finset.sum_nonneg fun j hj ↦ G.off_nonneg i j (ne_of_mem_erase hj).symm
  rw [G.off_sum] at hh
  linarith

def shifted (z : ℝ) : Matrix I I ℝ := diagonal (fun _ ↦ z) - G.Q

theorem shifted_diag (z : ℝ) (i : I) : G.shifted z i i = z - G.Q i i := by
  simp [shifted]

theorem shifted_off (z : ℝ) {i j : I} (h : i ≠ j) :
    G.shifted z i j = -G.Q i j := by
  simp [shifted,h]

theorem shifted_det_ne_zero {z : ℝ} (hz : 0 < z) : (G.shifted z).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hd : 0 < z-G.Q i i := by linarith [G.diag_nonpos i]
  rw [G.shifted_diag,Real.norm_eq_abs,abs_of_pos hd]
  have he : (∑ j ∈ univ.erase i, ‖G.shifted z i j‖) = -G.Q i i := by
    calc
      _ = ∑ j ∈ univ.erase i, G.Q i j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≠ j := (ne_of_mem_erase hj).symm
        rw [G.shifted_off z hij,norm_neg,Real.norm_eq_abs,
          abs_of_nonneg (G.off_nonneg i j hij)]
      _ = _ := G.off_sum i
  rw [he]
  linarith

/-- The source resolvent z(zI-Q) inverse, for every positive rate. -/
def resolvent (z : ℝ) : Matrix I I ℝ := z • (G.shifted z)⁻¹

theorem shifted_resolvent {z : ℝ} (hz : 0 < z) :
    G.shifted z * G.resolvent z = z • (1 : Matrix I I ℝ) := by
  rw [resolvent,Matrix.mul_smul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz))]

theorem resolvent_shifted {z : ℝ} (hz : 0 < z) :
    G.resolvent z * G.shifted z = z • (1 : Matrix I I ℝ) := by
  rw [resolvent,Matrix.smul_mul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz))]

theorem shifted_one (z : ℝ) : G.shifted z *ᵥ (1 : I → ℝ) = fun _ ↦ z := by
  rw [shifted,Matrix.sub_mulVec,Matrix.diagonal_const_mulVec]
  ext i
  simp [Matrix.mulVec,dotProduct,G.row_zero]

theorem resolvent_one {z : ℝ} (hz : 0 < z) :
    G.resolvent z *ᵥ (1 : I → ℝ) = 1 := by
  have hh := congrArg (fun M : Matrix I I ℝ ↦ M *ᵥ (1 : I → ℝ))
    (G.resolvent_shifted hz)
  rw [← Matrix.mulVec_mulVec,G.shifted_one] at hh
  have he : (fun _ : I ↦ z) = z • (1 : I → ℝ) := by ext i; simp
  rw [he,Matrix.mulVec_smul,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  ext i
  have hi := congrFun hh i
  change z * (G.resolvent z *ᵥ (1 : I → ℝ)) i = z * 1 at hi
  exact mul_left_cancel₀ (ne_of_gt hz) hi

/-- Solve a positive-rate world block in the filter-polynomial generator. -/
def rateSolution (z : ℝ) (f : I → ℝ) : I → ℝ := (G.shifted z)⁻¹ *ᵥ f

theorem rateSolution_spec {z : ℝ} (hz : 0 < z) (f : I → ℝ) (i : I) :
    z * G.rateSolution z f i - (G.Q *ᵥ G.rateSolution z f) i = f i := by
  have he : G.shifted z *ᵥ G.rateSolution z f = f := by
    rw [rateSolution,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz)),
      Matrix.one_mulVec]
  have hi := congrFun he i
  simpa only [shifted,Matrix.sub_mulVec,Matrix.mulVec_diagonal,Pi.sub_apply] using hi

end Generator
end
end MindFormal.A617Judgment.Episodes
