import MindFormal.Tools.A617Judgment.EpisodeCovariance
import MindFormal.Tools.A617Judgment.AccretiveFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option linter.style.header false

/-! Coercivity and invertibility of the full averaged relation row.
The antisymmetric part of H is retained throughout. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset MeasureTheory
open scoped BigOperators RealInnerProductSpace NNReal
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def rowMatrix (G : Generator I) (d : I → ℝ) (ν rate A β : ℝ) (i : I) : Matrix I I ℝ :=
  (1-β) • traceMoment G d ν rate A+(β*A*d i) • 1

def rowForce (G : Generator I) (d : I → ℝ) (ν rate A U β : ℝ) (i : I) : I → ℝ :=
  fun j ↦ (1-β)*U*crossMoment G d ν rate A j i+β*traceMoment G d ν rate A j i

theorem symmetricTraceMoment_quadratic (G : Generator I) (d : I → ℝ) (ν rate A : ℝ)
    (v : I → ℝ) :
    v ⬝ᵥ (symmetricTraceMoment G d ν rate A *ᵥ v) =
      v ⬝ᵥ (traceMoment G d ν rate A *ᵥ v) := by
  rw [symmetricTraceMoment_matrix,Matrix.smul_mulVec,dotProduct_smul,
    Matrix.add_mulVec,dotProduct_add,Matrix.dotProduct_transpose_mulVec]
  simp only [smul_eq_mul]
  ring

theorem matrix_isUnit_of_coercive (M : Matrix I I ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ v : I → ℝ, c*(∑ i, v i^2) ≤ v ⬝ᵥ (M *ᵥ v)) : IsUnit M := by
  have hzero (v : I → ℝ) (hv : M *ᵥ v = 0) : v = 0 := by
    have hh := hM v
    rw [hv,dotProduct_zero] at hh
    have hs : (∑ i, v i^2) ≤ 0 := by nlinarith
    ext i
    have hi : v i^2 ≤ ∑ j, v j^2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (v i)]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero
  rw [Matrix.mulVec_sub,hvw,sub_self]

variable [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

theorem rowMatrix_coercive (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1)
    {ν rate A β : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A) (hβ : β ≤ 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    (i : I) (v : I → ℝ) :
    (β*A*d i)*(∑ j, v j^2) ≤ v ⬝ᵥ (rowMatrix G d ν rate A β i *ᵥ v) := by
  have hp := symmetricTraceMoment_posSemidef G hir d hd hds hν hrate hA q hq hcap
  have hh := hp.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hh
  rw [symmetricTraceMoment_quadratic] at hh
  unfold rowMatrix
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul]
  have hs : v ⬝ᵥ v = ∑ j, v j^2 := by simp [dotProduct,pow_two]
  rw [hs]
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) hh]

theorem rowMatrix_isUnit (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {ν rate A β : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) (i : I) :
    IsUnit (rowMatrix G d ν rate A β i) :=
  matrix_isUnit_of_coercive _ (mul_pos (mul_pos hβ hA) (hdpos i))
    (rowMatrix_coercive G hir d hd hds hν hrate hA.le hβ1 q hq hcap i)

end
end MindFormal.A617Judgment.Episodes
