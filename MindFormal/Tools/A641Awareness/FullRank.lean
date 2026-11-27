import Mathlib.LinearAlgebra.Matrix.PosDef
import MindFormal.Tools.LoadedBrownian

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set
open scoped BigOperators Matrix
variable {I J : Type*} [Finite I] [Fintype J]

omit [Finite I] in
theorem fullrank_rows (L : Matrix I J ℝ) (hL : (L*L.transpose).PosDef) (i : I) :
    0 < loadNormSq (L i) := by
  simpa only [loadNormSq,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using
    (hL.diag_pos (i:=i))

/-- A right inverse follows from the stated positive-definite activity
Gram matrix. Controls remain on the finitely many original sources;
activity rows are never declared independent. -/
theorem fullrank_control (L : Matrix I J ℝ) (hL : (L*L.transpose).PosDef) (v : I → ℝ) :
    ∃ c : J → ℝ,∀ i,∑ j,L i j*c j=v i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hL.isUnit) v
  refine ⟨L.transpose*ᵥz,fun i ↦ ?_⟩
  have he : L*ᵥ(L.transpose*ᵥz)=v := by rw [Matrix.mulVec_mulVec];exact hz
  exact congrFun he i

theorem fullrank_tube_control (L : Matrix I J ℝ) (hL : (L*L.transpose).PosDef)
    (v : I → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (c : J → ℝ) (e : ℝ),0 < e ∧ ∀ (f : J → ℝ) (t : ℝ),
      (∀ j,|f j-c j*t| ≤ e) → ∀ i,|∑ j,L i j*f j-v i*t| ≤ b := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨c,hc⟩ := fullrank_control L hL v
  let S : ℝ := ∑ i,∑ j,|L i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let e := b/(1+S)
  have he : 0 < e := div_pos hb (by linarith)
  have hbe : S*e ≤ b := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 1+S)).mpr
    nlinarith
  refine ⟨c,e,he,fun f t hf i ↦ ?_⟩
  have hid : (∑ j,L i j*f j)-v i*t=∑ j,L i j*(f j-c j*t) := by
    simp_rw [mul_sub,← mul_assoc]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hc]
  rw [hid]
  calc
    |∑ j,L i j*(f j-c j*t)| ≤ ∑ j,|L i j*(f j-c j*t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,|L i j| * e := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = (∑ j,|L i j|) * e := (Finset.sum_mul _ _ _).symm
    _ ≤ S*e := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (L k j))
        (Finset.mem_univ i)) he.le
    _ ≤ b := hbe

end
end MindFormal.A641Awareness
