import MindFormal.Tools.A617Judgment.AccretiveIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option linter.style.header false

/-! Matrix exponentials act on the actual Euclidean finite vectors.
The conversion preserves multiplication and the entire exponential. -/
namespace MindFormal.A617Judgment
noncomputable section
open Matrix NormedSpace
open scoped BigOperators Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixOperator (M : Matrix I I ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  M.toEuclideanLin.toContinuousLinearMap

theorem matrixOperator_apply (M : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    matrixOperator M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := rfl

@[simp] theorem matrixOperator_zero : matrixOperator (0 : Matrix I I ℝ) = 0 := by
  ext v i
  change ((0 : Matrix I I ℝ) *ᵥ WithLp.ofLp v) i = 0
  simp
@[simp] theorem matrixOperator_one : matrixOperator (1 : Matrix I I ℝ) = 1 := by
  ext v i
  change ((1 : Matrix I I ℝ) *ᵥ WithLp.ofLp v) i = v i
  simp
@[simp] theorem matrixOperator_add (M N : Matrix I I ℝ) :
    matrixOperator (M+N) = matrixOperator M+matrixOperator N := by
  ext v i
  change ((M+N) *ᵥ WithLp.ofLp v) i = (M *ᵥ WithLp.ofLp v) i+(N *ᵥ WithLp.ofLp v) i
  simp [Matrix.add_mulVec]
@[simp] theorem matrixOperator_mul (M N : Matrix I I ℝ) :
    matrixOperator (M*N) = matrixOperator M*matrixOperator N := by
  ext v i
  change ((M*N) *ᵥ WithLp.ofLp v) i = (M *ᵥ (N *ᵥ WithLp.ofLp v)) i
  rw [Matrix.mulVec_mulVec]
@[simp] theorem matrixOperator_smul (a : ℝ) (M : Matrix I I ℝ) :
    matrixOperator (a • M) = a • matrixOperator M := by
  ext v i
  change ((a • M) *ᵥ WithLp.ofLp v) i = a*((M *ᵥ WithLp.ofLp v) i)
  simp [Matrix.smul_mulVec]

def matrixOperatorHom : Matrix I I ℝ →ₐ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) where
  toFun := matrixOperator
  map_zero' := matrixOperator_zero
  map_one' := matrixOperator_one
  map_add' := matrixOperator_add
  map_mul' := matrixOperator_mul
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      matrixOperator_smul,matrixOperator_one]

theorem matrixOperator_exp (M : Matrix I I ℝ) :
    matrixOperator (NormedSpace.exp M) = NormedSpace.exp (matrixOperator M) := by
  have hc : Continuous (matrixOperatorHom (I := I)) :=
    LinearMap.continuous_of_finiteDimensional (matrixOperatorHom (I := I)).toLinearMap
  exact NormedSpace.map_exp (matrixOperatorHom (I := I)) hc M

end
end MindFormal.A617Judgment
