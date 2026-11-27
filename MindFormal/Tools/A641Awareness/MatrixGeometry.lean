import MindFormal.Tools.A641Awareness.LowRank

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Module Set
open scoped BigOperators RealInnerProductSpace
attribute [local instance] Classical.decEq

variable {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]

def matrixSquare (A : Matrix R C ℝ) : ℝ := ∑ i,∑ j,A i j^2

def matrixNorm (A : Matrix R C ℝ) : ℝ := Real.sqrt (matrixSquare A)

def matrixTail (A : Matrix R C ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (spectralTailSquare (Matrix.toEuclideanLin A) m)

theorem hsSquare_basis {E F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype I] (b : OrthonormalBasis I ℝ E) (A : E →ₗ[ℝ] F) :
    hsSquare A=∑ i,‖A (b i)‖^2 := by
  let c := stdOrthonormalBasis ℝ F
  have he (x : E) (k : Fin (finrank ℝ F)) : ⟪c k,A x⟫=⟪x,A.adjoint (c k)⟫ := by
    rw [A.adjoint_inner_right,real_inner_comm]
  unfold hsSquare
  simp_rw [← c.sum_sq_inner_right,he]
  rw [Finset.sum_comm,Finset.sum_comm (γ:=I)]
  simp_rw [(stdOrthonormalBasis ℝ E).sum_sq_inner_right,b.sum_sq_inner_right]

theorem hsSquare_matrix (A : Matrix R C ℝ) :
    hsSquare (Matrix.toEuclideanLin A)=matrixSquare A := by
  rw [hsSquare_basis (EuclideanSpace.basisFun C ℝ)]
  simp only [matrixSquare,EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single]

omit [Fintype R] in
theorem matrix_rank [Finite R] (A : Matrix R C ℝ) :
    finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))=A.rank := by
  let := Fintype.ofFinite R
  exact (A.rank_eq_finrank_range_toLin
    (EuclideanSpace.basisFun R ℝ).toBasis (EuclideanSpace.basisFun C ℝ).toBasis).symm

theorem matrixTail_le (A B : Matrix R C ℝ) {m : ℕ} (hb : B.rank ≤ m) :
    matrixTail A m ≤ matrixNorm (A-B) := by
  unfold matrixTail matrixNorm
  apply Real.sqrt_le_sqrt
  have hh := spectralTailSquare_le (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) m
    (by simpa only [matrix_rank] using hb)
  simpa only [← map_sub,hsSquare_matrix] using hh

theorem matrixNorm_rows (A : Matrix R C ℝ) :
    matrixNorm A=Real.sqrt (∑ i,‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ C)‖^2) := by
  simp only [matrixNorm,matrixSquare,EuclideanSpace.real_norm_sq_eq]

theorem matrixNorm_nonneg (A : Matrix R C ℝ) : 0 ≤ matrixNorm A := Real.sqrt_nonneg _

theorem matrixNorm_eq_norm (A : Matrix R C ℝ) :
    matrixNorm A=‖(WithLp.toLp 2 (fun r : R × C ↦ A r.1 r.2) : EuclideanSpace ℝ (R × C))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  simp only [matrixNorm,matrixSquare,Fintype.sum_prod_type]

theorem matrixNorm_add (A B : Matrix R C ℝ) : matrixNorm (A+B) ≤ matrixNorm A+matrixNorm B := by
  simp only [matrixNorm_eq_norm]
  change ‖(WithLp.toLp 2 (fun r : R × C ↦ A r.1 r.2) : EuclideanSpace ℝ (R × C))+
    WithLp.toLp 2 (fun r : R × C ↦ B r.1 r.2)‖ ≤ _
  exact norm_add_le _ _

theorem matrixNorm_neg (A : Matrix R C ℝ) : matrixNorm (-A)=matrixNorm A := by
  simp only [matrixNorm_eq_norm]
  change ‖-(WithLp.toLp 2 (fun r : R × C ↦ A r.1 r.2) : EuclideanSpace ℝ (R × C))‖ = _
  exact norm_neg _

theorem matrixNorm_sub (A B : Matrix R C ℝ) : matrixNorm (A-B) ≤ matrixNorm A+matrixNorm B := by
  simpa only [sub_eq_add_neg,matrixNorm_neg] using matrixNorm_add A (-B)

theorem matrixNorm_mul (L : Matrix D R ℝ) (A : Matrix R C ℝ) :
    matrixNorm (L*A) ≤ ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖*matrixNorm A := by
  have hsum : matrixSquare (L*A) ≤
      ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖^2*matrixSquare A := by
    rw [← hsSquare_matrix,hsSquare_basis (EuclideanSpace.basisFun C ℝ),
      ← hsSquare_matrix,hsSquare_basis (EuclideanSpace.basisFun C ℝ),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have he : Matrix.toEuclideanLin (L*A) (EuclideanSpace.basisFun C ℝ j)=
        Matrix.toEuclideanLin L (Matrix.toEuclideanLin A (EuclideanSpace.basisFun C ℝ j)) := by
      change Matrix.toLpLin 2 2 (L*A) _ = _
      rw [Matrix.toLpLin_mul 2 2 2,LinearMap.comp_apply]
    rw [he]
    have hh := (Matrix.toEuclideanLin L).toContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanLin A (EuclideanSpace.basisFun C ℝ j))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa only [mul_pow,LinearMap.coe_toContinuousLinearMap'] using hs
  unfold matrixNorm
  calc
    _ ≤ Real.sqrt (‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖^2*matrixSquare A) :=
      Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end
end MindFormal.A641Awareness
