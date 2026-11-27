import MindFormal.Tools.A617Judgment.EpisodePositiveAverage
import Mathlib.LinearAlgebra.Matrix.PosDef
set_option linter.style.header false

/-! The symmetric part of the complete trace/activity moment is positive
semidefinite because it is the computed average of trace squares. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology NNReal ENNReal BigOperators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
namespace Quadratic

def traceSquare (a : I → ℝ) : Quadratic I :=
  ∑ i, ∑ j, (a i*a j) • rrPolynomial i j 1

theorem eval_traceSquare (a : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (traceSquare a) s x r = (∑ i, a i*r i)^2 := by
  change evalMap s x r (traceSquare a) = _
  simp only [traceSquare,map_sum,map_smul,smul_eq_mul]
  change (∑ i,∑ j,(a i*a j)*eval (rrPolynomial i j 1) s x r) = _
  simp only [eval_rrPolynomial,Pi.one_apply,one_mul]
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem average_traceSquare (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (a : I → ℝ) :
    average G d ν rate A (traceSquare a) =
      ∑ i,∑ j,a i*((traceMoment G d ν rate A i j+traceMoment G d ν rate A j i)/2)*a j := by
  change averageMap G d ν rate A (traceSquare a) = _
  simp only [traceSquare,map_sum,map_smul,smul_eq_mul]
  change (∑ i,∑ j,(a i*a j)*average G d ν rate A (rrPolynomial i j 1)) = _
  simp_rw [average_rr G d hd hν hrate]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Quadratic

def symmetricTraceMoment (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) : Matrix I I ℝ :=
  fun i j ↦ (traceMoment G d ν rate A i j+traceMoment G d ν rate A j i)/2

theorem symmetricTraceMoment_matrix (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) :
    symmetricTraceMoment G d ν rate A = (1/2 : ℝ) •
      (traceMoment G d ν rate A+(traceMoment G d ν rate A)ᵀ) := by
  ext i j
  simp [symmetricTraceMoment,div_eq_mul_inv,mul_comm]

variable [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

theorem symmetricTraceMoment_posSemidef (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i) :
    (symmetricTraceMoment G d ν rate A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    simp [symmetricTraceMoment,add_comm]
  · intro a
    have hh := Quadratic.average_nonneg_on_box G hir d hd hds (Quadratic.traceSquare a)
      hν hrate hA q hq hcap (fun s x r _ _ ↦ by
        rw [Quadratic.eval_traceSquare]
        exact sq_nonneg _)
    rw [Quadratic.average_traceSquare G d hd hν hrate] at hh
    simpa [dotProduct,Matrix.mulVec,symmetricTraceMoment,Finset.mul_sum,mul_assoc] using hh

end
end MindFormal.A617Judgment.Episodes
