import MindFormal.Tools.A595Carried.StationaryTrace
import MindFormal.Tools.A595Carried.CoerciveAffine

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} {Λ : Type*} [Fintype Λ]

def matrixOperator (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matrixOperator_inner (A : Matrix (Fin N) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    inner ℝ z (matrixOperator A z) = ∑ j, ∑ l, z j*A j l*z l := by
  simp [matrixOperator,Matrix.toEuclideanLin,Matrix.toLpLin_apply,PiLp.inner_apply,
    Matrix.mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

def traceMomentMatrix (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := fun j l ↦ ∑ k, γ k*(S k).cross j l

theorem traceMoment_nonneg (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ inner ℝ z (matrixOperator (traceMomentMatrix S γ) z) := by
  rw [matrixOperator_inner]
  have he : (∑ j, ∑ l, z j*traceMomentMatrix S γ j l*z l) =
      ∑ k, γ k*(∑ j, ∑ l, z j*(S k).cross j l*z l) := by
    simp_rw [traceMomentMatrix,Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ j, ∑ k, ∑ l, z j*(γ k*(S k).cross j l)*z l := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ l, z j*(γ k*(S k).cross j l)*z l := Finset.sum_comm
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ k) ((S k).cross_nonneg z)

def stationaryLoss (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (M β meanActivity : ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  M • ((β*meanActivity) • ContinuousLinearMap.id ℝ _+
    (1-β) • matrixOperator (traceMomentMatrix S γ))

theorem stationaryLoss_coercive (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) {M β a : ℝ} (hM : 0 < M) (_hβ : 0 < β)
    (hβ1 : β < 1) (_ha : 0 < a) (z : EuclideanSpace ℝ (Fin N)) :
    (M*β*a)*‖z‖^2 ≤ inner ℝ z (stationaryLoss S γ M β a z) := by
  have hp := traceMoment_nonneg S γ hγ z
  simp only [stationaryLoss,smul_apply,add_apply,
    ContinuousLinearMap.id_apply,inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sub_pos.mpr hβ1).le hp]

def stationaryForcing (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ)
    (M β : ℝ) (drive activity : Ω → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun j ↦ M*∑ k,γ k*(∫ ω,(S k).r 0 ω j*((1-β)*drive ω+β*activity ω) ∂μ))

end
end MindFormal.A595Carried
