import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! AN4's reflecting-chain cosine basis, including the endpoints.
The finite Chebyshev quadrature identity proves orthogonality; finite
matrix inversion proves completeness. The eigenvalue and single-step
maximum-norm estimates are proved without supplied spectral identities.
This is partial support: it does not assert AN4's full forced profile,
invariant total plane, or semigroup/pulse maximum-norm estimate. -/
open scoped Matrix
open Finset Real Polynomial
open Polynomial.Chebyshev
noncomputable section
namespace MindFormal.Judgment.Chain

def cosine {m : ℕ} (j i : Fin m) : ℝ :=
  cos ((j:ℝ)*(((2*(i:ℝ)+1)/(2*(m:ℝ)))*Real.pi))

 theorem cosine_orthogonal {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    ∑ i, cosine j i*cosine k i =
      if j=k then (if j.val=0 then (m:ℝ) else (m:ℝ)/2) else 0 := by
  have hdeg : ((T ℝ (j:ℕ))*(T ℝ (k:ℕ))).degree < 2*m := by
    rw [degree_mul, degree_T, degree_T]
    norm_cast
    exact_mod_cast (by omega : j.val+k.val < 2*m)
  have h := integral_eq_sumZeroes (P := (T ℝ (j:ℕ))*(T ℝ (k:ℕ))) (by omega : m ≠ 0) hdeg
  simp only [eval_mul, sumZeroes, T_real_cos] at h
  have hs : (Real.pi/(m:ℝ))*(∑ i,cosine j i*cosine k i) =
      ∫ x, (T ℝ (j:ℕ)).eval x*(T ℝ (k:ℕ)).eval x ∂measureT := by
    rw [h]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with hjk hj
  · subst k
    have jz : (j:ℕ)=0 := hj
    simp only [jz, Nat.cast_zero] at hs
    rw [integral_eval_T_real_mul_self_measureT_zero] at hs
    apply mul_left_cancel₀ (div_ne_zero Real.pi_ne_zero hmR)
    rw [hs]
    field_simp
  · subst k
    rw [integral_T_real_mul_self_measureT_of_ne_zero hj] at hs
    apply mul_left_cancel₀ (div_ne_zero Real.pi_ne_zero hmR)
    rw [hs]
    field_simp
  · rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (fun h ↦ hjk (Fin.ext h))] at hs
    exact (mul_eq_zero.mp hs).resolve_left (div_ne_zero Real.pi_ne_zero hmR)


def modeScale {m : ℕ} (j : Fin m) : ℝ :=
  Real.sqrt ((if j.val=0 then 1 else 2)/(m:ℝ))
def phi {m : ℕ} (j i : Fin m) : ℝ := modeScale j*cosine j i

theorem phi_orthogonal {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    ∑ i, phi j i*phi k i = if j=k then 1 else 0 := by
  have hf : (∑ i, phi j i*phi k i) =
      modeScale j*modeScale k*∑ i, cosine j i*cosine k i := by
    simp only [phi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hf,cosine_orthogonal hm]
  split_ifs with hjk hj
  · subst k
    have hs : modeScale j^2=1/(m:ℝ) := by
      simp only [modeScale,hj,ite_true]
      exact Real.sq_sqrt (by positivity)
    rw [← sq,hs]
    field_simp
  · subst k
    have hs : modeScale j^2=2/(m:ℝ) := by
      simp only [modeScale,hj,ite_false]
      exact Real.sq_sqrt (by positivity)
    rw [← sq,hs]
    field_simp
  · ring

theorem phi_complete {m : ℕ} (hm : 0 < m) (i a : Fin m) :
    ∑ j, phi j i*phi j a = if i=a then 1 else 0 := by
  let C : Matrix (Fin m) (Fin m) ℝ := phi
  have hC : C*C.transpose=1 := by
    ext j k
    change (∑ i, phi j i*phi k i) = if j=k then 1 else 0
    exact phi_orthogonal hm j k
  have hC' : C.transpose*C=1 := (mul_eq_one_comm).mp hC
  have h := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A i a) hC'
  change (∑ j, phi j i*phi j a) = if i=a then 1 else 0 at h
  exact h



def wave (θ z : ℝ) : ℝ := cos (θ*(z+1/2))
def neighbors {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ((if h : i.val=0 then x i else x ⟨i.val-1, by omega⟩)+
   (if h : i.val+1<m then x ⟨i.val+1,h⟩ else x i))/2

theorem wave_step (θ z : ℝ) :
    (wave θ (z-1)+wave θ (z+1))/2=cos θ*wave θ z := by
  unfold wave
  rw [show θ*(z-1+1/2)=θ*(z+1/2)-θ by ring,
      show θ*(z+1+1/2)=θ*(z+1/2)+θ by ring,
      Real.cos_sub,Real.cos_add]
  ring

theorem wave_left (θ : ℝ) : wave θ (-1)=wave θ 0 := by
  unfold wave
  rw [show θ*(-1+1/2)=-(θ*(0+1/2)) by ring,Real.cos_neg]

theorem wave_right {m : ℕ} (hm : 0 < m) (j : Fin m) :
    wave ((j:ℝ)*Real.pi/(m:ℝ)) (m:ℝ)=
      wave ((j:ℝ)*Real.pi/(m:ℝ)) ((m:ℝ)-1) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold wave
  rw [show (j:ℝ)*Real.pi/(m:ℝ)*((m:ℝ)+1/2)=
        (j:ℝ)*Real.pi+(j:ℝ)*Real.pi/(m:ℝ)/2 by field_simp,
      show (j:ℝ)*Real.pi/(m:ℝ)*((m:ℝ)-1+1/2)=
        (j:ℝ)*Real.pi-(j:ℝ)*Real.pi/(m:ℝ)/2 by field_simp; ring,
      Real.cos_add,Real.cos_sub,Real.sin_nat_mul_pi]
  ring

theorem cosine_wave {m : ℕ} (j i : Fin m) :
    cosine j i=wave ((j:ℝ)*Real.pi/(m:ℝ)) (i:ℝ) := by
  unfold cosine wave
  congr 1
  ring

theorem cosine_eigen {m : ℕ} (hm : 0 < m) (j i : Fin m) :
    neighbors (cosine j) i=cos ((j:ℝ)*Real.pi/(m:ℝ))*cosine j i := by
  simp only [neighbors,cosine_wave]
  let θ : ℝ := (j:ℝ)*Real.pi/(m:ℝ)
  have hl : (if h : i.val=0 then wave θ (i:ℝ)
      else wave θ (↑(⟨i.val-1,by omega⟩ : Fin m):ℝ))=wave θ ((i:ℝ)-1) := by
    split_ifs with hi
    · simp only [hi,Nat.cast_zero,zero_sub]
      exact (wave_left θ).symm
    · simp only [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
  have hr : (if h : i.val+1<m then wave θ (↑(⟨i.val+1,h⟩ : Fin m):ℝ)
      else wave θ (i:ℝ))=wave θ ((i:ℝ)+1) := by
    split_ifs with hi
    · simp
    · have him : (i:ℝ)=(m:ℝ)-1 := by
        have hnat : i.val+1=m := by omega
        have hreal : (i.val:ℝ)+1=(m:ℝ) := by exact_mod_cast hnat
        linarith
      rw [him,sub_add_cancel]
      exact (wave_right hm j).symm
  change ((if h : i.val=0 then wave θ (i:ℝ) else wave θ (↑(⟨i.val-1,by omega⟩ : Fin m):ℝ))+
    (if h : i.val+1<m then wave θ (↑(⟨i.val+1,h⟩ : Fin m):ℝ) else wave θ (i:ℝ)))/2=
      cos θ*wave θ (i:ℝ)
  rw [hl,hr]
  exact wave_step θ (i:ℝ)



/-- The reflecting nearest-neighbour average is a contraction in the
coordinate maximum norm. This is a single-step estimate, not AN4's full
semigroup or pulse bound. -/
theorem neighbors_bound {m : ℕ} (x : Fin m → ℝ) (B : ℝ)
    (h : ∀ i, |x i| ≤ B) (i : Fin m) : |neighbors x i| ≤ B := by
  have hl : |(if h : i.val=0 then x i else x ⟨i.val-1,by omega⟩)| ≤ B := by
    split_ifs <;> exact h _
  have hr : |(if h : i.val+1<m then x ⟨i.val+1,h⟩ else x i)| ≤ B := by
    split_ifs <;> exact h _
  rw [neighbors,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (abs_add_le _ _).trans (by linarith)

/-- The same computed cosine modes diagonalize the source's reflecting
operator, including both endpoint diagonal entries. -/
theorem phi_eigen {m : ℕ} (hm : 0 < m) (j i : Fin m) :
    neighbors (phi j) i=cos ((j:ℝ)*Real.pi/(m:ℝ))*phi j i := by
  have he := cosine_eigen hm j i
  unfold neighbors phi at *
  split_ifs at * <;> linear_combination (modeScale j)*he

end MindFormal.Judgment.Chain
