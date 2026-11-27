import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A640Standards.QuotientMatrix
noncomputable section
open Matrix
open scoped BigOperators Matrix
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I] [Nonempty I]

def repair (P : Matrix I I ℝ) (v : I → ℝ) : Matrix I I ℝ :=
  1-P+Matrix.of (fun (_ : I) j ↦ v j)

def stationary (P : Matrix I I ℝ) (v : I → ℝ) : I → ℝ := v ᵥ* (repair P v)⁻¹

omit [Nonempty I] in
theorem repair_apply (P : Matrix I I ℝ) (v z : I → ℝ) (i : I) :
    (repair P v *ᵥ z) i=z i-(P *ᵥ z) i+∑ j, v j*z j := by
  simp only [repair,add_mulVec,sub_mulVec,one_mulVec,Pi.add_apply,Pi.sub_apply]
  rfl

omit [Nonempty I] in
theorem weighted_bounds (P : Matrix I I ℝ)
    (hP : P ∈ rowStochastic ℝ I) (z : I → ℝ) (lo hi : I)
    (hl : ∀ j, z lo ≤ z j) (hh : ∀ j, z j ≤ z hi) (i : I) :
    z lo ≤ (P *ᵥ z) i ∧ (P *ᵥ z) i ≤ z hi := by
  have hs := sum_row_of_mem_rowStochastic hP i
  constructor
  · calc
      z lo = ∑ j, P i j*z lo := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ ∑ j, P i j*z j := Finset.sum_le_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left (hl j) (nonneg_of_mem_rowStochastic hP))
  · calc
      (P *ᵥ z) i ≤ ∑ j, P i j*z hi := Finset.sum_le_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left (hh j) (nonneg_of_mem_rowStochastic hP))
      _ = z hi := by rw [← Finset.sum_mul,hs,one_mul]

/-- The maximum principle constructs the inverse without assuming a
stationary distribution. The simple one-eigenspace is the printed hold. -/
theorem repair_isUnit (P : Matrix I I ℝ) (v : I → ℝ)
    (hP : P ∈ rowStochastic ℝ I) (hv : ∑ i, v i = 1)
    (simple : ∀ z, P *ᵥ z = z → ∃ c, z = fun _ ↦ c) : IsUnit (repair P v) := by
  have kernel (z : I → ℝ) (hz : repair P v *ᵥ z=0) : z=0 := by
    obtain ⟨lo,_,hl⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
    obtain ⟨hi,_,hh⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    have hb := weighted_bounds P hP z lo hi (fun j ↦ hl j (Finset.mem_univ j))
      (fun j ↦ hh j (Finset.mem_univ j))
    have hlo := congrFun hz lo
    have hhi := congrFun hz hi
    rw [repair_apply] at hlo hhi
    have hc : ∑ j, v j*z j=0 := by
      have h1 := (hb lo).1
      have h2 := (hb hi).2
      simp only [Pi.zero_apply] at hlo hhi
      linarith
    have he : P *ᵥ z=z := by
      funext i
      have h := congrFun hz i
      rw [repair_apply,hc] at h
      simpa using (sub_eq_zero.mp (by simpa using h : z i-(P *ᵥ z) i=0)).symm
    obtain ⟨c,rfl⟩ := simple z he
    simp only [← Finset.sum_mul,hv,one_mul] at hc
    exact funext (fun _ ↦ hc)
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  exact sub_eq_zero.mp (kernel (x-y) (by rw [mulVec_sub,hxy,sub_self]))

/-- The displayed inverse is a nonnegative unit-mass invariant row,
and the unique such row. No existence hypothesis is added. -/
theorem stationary_formula (P : Matrix I I ℝ) (v : I → ℝ)
    (hP : P ∈ rowStochastic ℝ I) (hv : ∑ i, v i = 1)
    (simple : ∀ z, P *ᵥ z = z → ∃ c, z = fun _ ↦ c) :
    (∀ j, 0 ≤ stationary P v j) ∧ (∑ j, stationary P v j=1) ∧
      stationary P v ᵥ* P=stationary P v ∧
      ∀ q : I → ℝ, (∑ j, q j=1) → q ᵥ* P=q → q=stationary P v := by
  let A := repair P v
  have hu := repair_isUnit P v hP hv simple
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hleft := Matrix.nonsing_inv_mul A hd
  have hright := Matrix.mul_nonsing_inv A hd
  have hAone : A *ᵥ (1 : I → ℝ)=1 := by
    funext i
    rw [repair_apply]
    simp [one_vecMul_of_mem_rowStochastic hP,hv]
  have hrow : stationary P v ᵥ* A=v := by
    change (v ᵥ* A⁻¹) ᵥ* A=v
    rw [vecMul_vecMul,hleft,vecMul_one]
  have hmass : ∑ j, stationary P v j=1 := by
    rw [← dotProduct_one,← hAone,dotProduct_mulVec,hrow,dotProduct_one,hv]
  have equation (q : I → ℝ) (j : I) :
      (q ᵥ* A) j=q j-(q ᵥ* P) j+(∑ k, q k)*v j := by
    simp only [A,repair,vecMul_add,vecMul_sub,vecMul_one,Pi.add_apply,Pi.sub_apply]
    congr 1
    simp only [vecMul,dotProduct,Finset.sum_mul]
    rfl
  have hinv : stationary P v ᵥ* P=stationary P v := by
    funext j
    have h := congrFun hrow j
    rw [equation,hmass,one_mul] at h
    linarith
  refine ⟨?_,hmass,hinv,?_⟩
  · intro j
    let z : I → ℝ := fun i ↦ A⁻¹ i j
    obtain ⟨lo,_,hl⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
    have hb : z lo ≤ (P *ᵥ z) lo := by
      calc
        z lo = ∑ k, P lo k*z lo := by
          rw [← Finset.sum_mul,sum_row_of_mem_rowStochastic hP lo,one_mul]
        _ ≤ ∑ k, P lo k*z k := Finset.sum_le_sum (fun k _ ↦
          mul_le_mul_of_nonneg_left (hl k (Finset.mem_univ k))
            (nonneg_of_mem_rowStochastic hP))
    have hz : (A *ᵥ z) lo=(1 : Matrix I I ℝ) lo j := congrFun (congrFun hright lo) j
    rw [show A=repair P v from rfl,repair_apply] at hz
    have hdelta : 0 ≤ (1 : Matrix I I ℝ) lo j := by simp [Matrix.one_apply]; split_ifs <;> norm_num
    change 0 ≤ ∑ i, v i*z i
    linarith
  · intro q hq hqP
    have hqA : q ᵥ* A=v := by
      funext j
      rw [equation,hqP,hq]
      ring
    calc
      q = (q ᵥ* A) ᵥ* A⁻¹ := by rw [vecMul_vecMul,hright,vecMul_one]
      _ = stationary P v := by rw [hqA]; rfl

end
end MindFormal.A640Standards.QuotientMatrix
