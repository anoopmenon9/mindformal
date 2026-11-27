import MindFormal.Tools.GroupsWorld.FiniteTaylor
import Mathlib.Algebra.BigOperators.Pi
set_option linter.style.header false

/-! Coordinate expansion and the pathwise finite-state Taylor identity.
The norm estimate uses the sum of squared state increments, independently
of the number of original Brownian sources. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set Filter
open scoped NNReal Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

variable {I : Type*} [Fintype I] [DecidableEq I]

def stateBasis (i : I) : I → ℝ := Pi.single i 1

theorem finite_linear_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (I → ℝ) →L[ℝ] G) (h : I → ℝ) :
    L h = ∑ i, h i • L (stateBasis i) := by
  conv_lhs => rw [pi_eq_sum_univ' h]
  simp only [map_sum, map_smul, stateBasis]

def stateFirst (F : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  fderiv ℝ F x (stateBasis i)

def stateSecond (F : (I → ℝ) → ℝ) (x : I → ℝ) (i k : I) : ℝ :=
  secondFDeriv F x (stateBasis i) (stateBasis k)

theorem stateFirst_continuous {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i : I) :
    Continuous (fun x ↦ stateFirst F x i) := by
  exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem stateSecond_continuous {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i k : I) :
    Continuous (fun x ↦ stateSecond F x i k) := by
  exact ((secondFDeriv_continuous hF).clm_apply continuous_const).clm_apply continuous_const

theorem stateFirst_expansion (F : (I → ℝ) → ℝ) (x h : I → ℝ) :
    fderiv ℝ F x h = ∑ i, stateFirst F x i * h i := by
  simpa only [stateFirst, smul_eq_mul, mul_comm] using finite_linear_apply (fderiv ℝ F x) h

theorem stateSecond_expansion (F : (I → ℝ) → ℝ) (x h : I → ℝ) :
    secondFDeriv F x h h = ∑ i, ∑ k, stateSecond F x i k * h i * h k := by
  rw [finite_linear_apply (secondFDeriv F x) h]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [finite_linear_apply (secondFDeriv F x (stateBasis i)) h, Finset.mul_sum]
  simp only [smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [stateSecond]
  ring

omit [DecidableEq I] in
theorem state_norm_sq_le_sum (h : I → ℝ) : ‖h‖ ^ 2 ≤ ∑ i, h i ^ 2 := by
  have hb : ‖h‖ ≤ Real.sqrt (∑ i, h i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (h j)) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

theorem discrete_secondTaylor (F : (I → ℝ) → ℝ) (x : ℕ → I → ℝ) (n : ℕ) :
    F (x n) - F (x 0) = ∑ k ∈ Finset.range n,
      ((∑ i, stateFirst F (x k) i * (x (k + 1) i - x k i)) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, stateSecond F (x k) i j *
          (x (k + 1) i - x k i) * (x (k + 1) j - x k j)) +
            secondTaylorRemainder F (x k) (x (k + 1))) := by
  have ht : (∑ k ∈ Finset.range n, (F (x (k + 1)) - F (x k))) = F (x n) - F (x 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← ht]
  apply Finset.sum_congr rfl
  intro k _
  rw [secondTaylorRemainder, stateFirst_expansion, stateSecond_expansion]
  simp only [Pi.sub_apply]
  ring

end
end MindFormal.GroupsWorld
