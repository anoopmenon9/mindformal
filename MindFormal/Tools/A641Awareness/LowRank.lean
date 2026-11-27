import Mathlib
import Mathlib.Analysis.InnerProductSpace.SingularValues

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Module Set
open scoped BigOperators RealInnerProductSpace
attribute [local instance] Classical.decEq

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def hsSquare (A : E →ₗ[ℝ] F) : ℝ :=
  ∑ j,‖A (stdOrthonormalBasis ℝ E j)‖^2

omit [FiniteDimensional ℝ F] in
theorem hsSquare_nonneg (A : E →ₗ[ℝ] F) : 0 ≤ hsSquare A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem orthonormal_images_le_hsSquare {I : Type*} [Fintype I]
    (A : E →ₗ[ℝ] F) (v : I → E) (hv : Orthonormal ℝ v) :
    (∑ i,‖A (v i)‖^2) ≤ hsSquare A := by
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  have he (x : E) (y : Fin (finrank ℝ F)) : ⟪c y, A x⟫ = ⟪x,A.adjoint (c y)⟫ := by
    rw [A.adjoint_inner_right,real_inner_comm]
  calc
    _ = ∑ i,∑ k,⟪v i,A.adjoint (c k)⟫^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← c.sum_sq_inner_right]
      simp_rw [he]
    _ = ∑ k,∑ i,⟪v i,A.adjoint (c k)⟫^2 := Finset.sum_comm
    _ ≤ ∑ k,‖A.adjoint (c k)‖^2 := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Real.norm_eq_abs,sq_abs] using
        hv.sum_inner_products_le (s:=Finset.univ) (A.adjoint (c k))
    _ = ∑ j,∑ k,⟪c k,A (b j)⟫^2 := by
      simp_rw [← b.sum_sq_inner_right,← he]
      exact Finset.sum_comm
    _ = hsSquare A := by
      unfold hsSquare
      apply Finset.sum_congr rfl
      intro j _
      exact c.sum_sq_inner_right _

theorem singular_image_square (A : E →ₗ[ℝ] F) (v : E) :
    ‖A v‖^2=∑ j : Fin (finrank ℝ E),A.singularValues j^2*
      ⟪A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j,v⟫^2 := by
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have hd (j : Fin (finrank ℝ E)) :
      ⟪b j,(A.adjoint ∘ₗ A) v⟫=
        A.isSymmetric_adjoint_comp_self.eigenvalues rfl j*⟪b j,v⟫ := by
    simpa [b,OrthonormalBasis.repr_apply_apply] using
      A.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl v j
  calc
    _ = ⟪v,(A.adjoint ∘ₗ A) v⟫ := by
      rw [LinearMap.comp_apply,A.adjoint_inner_right,real_inner_self_eq_norm_sq]
    _ = ∑ j,⟪v,b j⟫*⟪b j,(A.adjoint ∘ₗ A) v⟫ := (b.sum_inner_mul_inner _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hd,real_inner_comm v (b j),← A.sq_singularValues_fin rfl j]
      ring

/-- Allocate at most one unit to each eigenvalue; the cheapest retained
trace is in the tail. This elementary inequality is the spectral step in
the Frobenius low-rank bound, rather than an assumed approximation bill. -/
theorem weighted_tail {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I)
    (eig w : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ i,0 ≤ w i ∧ w i ≤ 1)
    (hlo : ∀ i ∈ sᶜ,eig i ≤ c) (hhi : ∀ i ∈ s,c ≤ eig i)
    (hmass : ((sᶜ).card:ℝ) ≤ ∑ i,w i) :
    (∑ i ∈ sᶜ,eig i) ≤ ∑ i,eig i*w i := by
  have hi (i : I) : (if i ∈ sᶜ then eig i else 0) ≤
      eig i*w i-c*w i+(if i ∈ sᶜ then c else 0) := by
    by_cases hs : i ∈ sᶜ
    · simp only [ite_eq_left hs]
      nlinarith only [hlo i hs,(hw i).2,
        mul_nonneg (sub_nonneg.mpr (hlo i hs)) (sub_nonneg.mpr (hw i).2)]
    · simp only [ite_eq_right hs]
      have hh := hhi i (by simpa only [Finset.mem_compl,not_not] using hs)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (hw i).1]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hi i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left hmass hc]

def spectralTailSquare (A : E →ₗ[ℝ] F) (m : ℕ) : ℝ :=
  ∑ j : Fin (finrank ℝ E),if m ≤ j.val then A.singularValues j^2 else 0

/-- Every rank-at-most-m approximation pays the full squared singular
value tail. The proof uses the approximation's kernel, Bessel and the
internally selected sorted spectral basis of A* A. -/
theorem spectralTailSquare_le (A B : E →ₗ[ℝ] F) (m : ℕ)
    (hrank : finrank ℝ B.range ≤ m) :
    spectralTailSquare A m ≤ hsSquare (A-B) := by
  by_cases hm : finrank ℝ E ≤ m
  · have hz : spectralTailSquare A m=0 := by
      unfold spectralTailSquare
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (by have := j.isLt; omega)]
    rw [hz]
    exact hsSquare_nonneg _
  have hm' : m < finrank ℝ E := lt_of_not_ge hm
  let q : Fin (finrank ℝ E) := ⟨m,hm'⟩
  let s : Finset (Fin (finrank ℝ E)) := Finset.Iio q
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let v := fun k : Fin (finrank ℝ (LinearMap.ker B)) ↦
    ((stdOrthonormalBasis ℝ (LinearMap.ker B)) k : E)
  have hv : Orthonormal ℝ v :=
    (stdOrthonormalBasis ℝ (LinearMap.ker B)).orthonormal.comp_linearIsometry
      (LinearMap.ker B).subtypeₗᵢ
  let w := fun j ↦ ∑ k,⟪b j,v k⟫^2
  have hw (j : Fin (finrank ℝ E)) : 0 ≤ w j ∧ w j ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,?_⟩
    have hh := hv.sum_inner_products_le (s:=Finset.univ) (b j)
    rw [b.orthonormal.norm_eq_one j] at hh
    simpa only [w,Real.norm_eq_abs,sq_abs,one_pow,real_inner_comm] using hh
  have hmass : ((sᶜ).card:ℝ) ≤ ∑ j,w j := by
    have he : (∑ j,w j)=(finrank ℝ (LinearMap.ker B):ℝ) := by
      dsimp only [w]
      rw [Finset.sum_comm]
      simp_rw [b.sum_sq_inner_right,hv.norm_eq_one,one_pow]
      simp
    rw [he]
    have hr := B.finrank_range_add_finrank_ker
    have hc : (sᶜ).card=finrank ℝ E-m := by simp [s,q,Finset.card_compl]
    rw [hc]
    exact_mod_cast (show finrank ℝ E-m ≤ finrank ℝ (LinearMap.ker B) by omega)
  have hs := weighted_tail s (fun j ↦ A.singularValues j^2) w
    (A.singularValues m^2) (sq_nonneg _) hw
    (by
      intro j hj
      apply pow_le_pow_left₀ (A.singularValues_nonneg _) _ 2
      apply A.singularValues_antitone
      have hh : ¬ j < q := by simpa only [s,Finset.mem_compl,Finset.mem_Iio] using hj
      change ¬ j.val < m at hh
      exact le_of_not_gt hh)
    (by
      intro j hj
      apply pow_le_pow_left₀ (A.singularValues_nonneg _) _ 2
      apply A.singularValues_antitone
      have hh : j < q := by simpa only [s,Finset.mem_Iio] using hj
      change j.val < m at hh
      exact hh.le) hmass
  have he : spectralTailSquare A m=(∑ j ∈ sᶜ,A.singularValues j^2) := by
    unfold spectralTailSquare
    have hh : Finset.univ.filter (fun j : Fin (finrank ℝ E) ↦ m ≤ j.val)=sᶜ := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,
        s,Finset.mem_Iio]
      change m ≤ j.val ↔ ¬ j.val < m
      exact not_lt.symm
    rw [← Finset.sum_filter,hh]
  have hvB (k : Fin (finrank ℝ (LinearMap.ker B))) : B (v k)=0 :=
    ((stdOrthonormalBasis ℝ (LinearMap.ker B)) k).property
  calc
    _ ≤ ∑ j : Fin (finrank ℝ E),A.singularValues j^2*w j := he.trans_le hs
    _ = ∑ k,‖A (v k)‖^2 := by
      simp_rw [singular_image_square,w,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k,‖(A-B) (v k)‖^2 := by simp only [LinearMap.sub_apply,hvB,sub_zero]
    _ ≤ _ := orthonormal_images_le_hsSquare (A-B) v hv

end
end MindFormal.A641Awareness
