import MindFormal.Tools.A617Judgment.EpisodePolynomialLinear
set_option linter.style.header false

/-! The two filter resolvents commute because both are inverses of
scalar shifts of the same finite generator. Their actions are exactly the
coefficient solver actions used by the polynomial construction. -/
namespace MindFormal.A617Judgment.Episodes.Generator
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem shifted_eq_smul (G : Generator I) (z : ℝ) :
    G.shifted z = z • (1 : Matrix I I ℝ)-G.Q := by
  ext i j
  simp only [shifted,Matrix.sub_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  split_ifs <;> ring

theorem shifted_commute (G : Generator I) (z w : ℝ) : Commute (G.shifted z) (G.shifted w) := by
  rw [G.shifted_eq_smul,G.shifted_eq_smul]
  change (z • (1 : Matrix I I ℝ)-G.Q)*(w • 1-G.Q) =
    (w • (1 : Matrix I I ℝ)-G.Q)*(z • 1-G.Q)
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    smul_smul]
  rw [mul_comm z w]
  abel

theorem resolvent_commute (G : Generator I) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    G.resolvent z * G.resolvent w = G.resolvent w * G.resolvent z := by
  let _ := Matrix.invertibleOfIsUnitDet (G.shifted z)
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz))
  let _ := Matrix.invertibleOfIsUnitDet (G.shifted w)
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hw))
  have hi : (G.shifted z)⁻¹*(G.shifted w)⁻¹ = (G.shifted w)⁻¹*(G.shifted z)⁻¹ := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      ((G.shifted_commute z w).invOf_left.invOf_right).eq
  simp only [resolvent,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hi,mul_comm z w]

theorem resolvent_action (G : Generator I) (z : ℝ) (f : I → ℝ) :
    G.resolvent z *ᵥ f = z • G.rateSolution z f := by
  simp only [resolvent,rateSolution,Matrix.smul_mulVec]

theorem resolvent_product_action (G : Generator I) (z w : ℝ) (f : I → ℝ) :
    (G.resolvent z * G.resolvent w) *ᵥ f =
      z • G.rateSolution z (w • G.rateSolution w f) := by
  rw [← Matrix.mulVec_mulVec,G.resolvent_action,G.resolvent_action]

end
end MindFormal.A617Judgment.Episodes.Generator
