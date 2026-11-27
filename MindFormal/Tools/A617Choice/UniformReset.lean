import MindFormal.Tools.A617Choice.TrainingAlgebra
import MindFormal.Tools.A617Judgment.EpisodeMoments

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Matrix Finset A617Judgment.Episodes
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def resetGenerator (q : ℝ) (hq : 0 ≤ q) : Generator I where
  Q i j := q * (1 / (Fintype.card I : ℝ) - (if i = j then 1 else 0))
  off_nonneg := by
    intro i j hij
    simp only [hij, ite_false, sub_zero]
    positivity
  row_zero := by
    intro i
    rw [ ← Finset.mul_sum]
    simp [sum_sub_distrib, div_eq_mul_inv, Fintype.card_ne_zero]

omit [Nonempty I] in
theorem mean_single (i : I) : mean (Pi.single i (1 : ℝ)) = 1 / (Fintype.card I : ℝ) := by
  simp [mean]

theorem reset_mul (q : ℝ) (hq : 0 ≤ q) (v : I → ℝ) (i : I) :
    ((resetGenerator q hq).Q *ᵥ v) i = q * (mean v - v i) := by
  simp only [mulVec, dotProduct, resetGenerator, mul_sub, sub_mul]
  rw [sum_sub_distrib,  ← mul_sum]
  simp [mean, div_eq_mul_inv, mul_comm, mul_left_comm, mul_ite]

theorem reset_irreducible {q : ℝ} (hq : 0 < q) :
    (resetGenerator (I := I) q hq.le).Irreducible := by
  intro i j
  by_cases hij : i = j
  · subst j; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    simp only [resetGenerator, hij, ite_false, sub_zero]
    exact mul_pos hq (one_div_pos.mpr (by exact_mod_cast Fintype.card_pos))

theorem reset_stationary (q : ℝ) (hq : 0 ≤ q) :
    (fun _ : I ↦ 1 / (Fintype.card I : ℝ)) ᵥ* (resetGenerator q hq).Q = 0 := by
  ext j
  simp only [vecMul, dotProduct, resetGenerator, mul_sub]
  rw [sum_sub_distrib]
  simp [mul_ite, div_eq_mul_inv, Fintype.card_ne_zero]
  ring

omit [DecidableEq I] in
theorem reset_occupancy_sum : (∑ _ : I, 1 / (Fintype.card I : ℝ)) = 1 := by
  simp [Fintype.card_ne_zero]

def resetSolution (q z : ℝ) (f : I → ℝ) (i : I) : ℝ :=
  mean f / z + (f i - mean f) / (z + q)

omit [DecidableEq I] in
theorem resetSolution_mean {q z : ℝ} (f : I → ℝ) :
    mean (resetSolution q z f) = mean f / z := by
  unfold resetSolution
  rw [mean_add, mean_const, mean_div, mean_sub, mean_const, sub_self, zero_div, add_zero]

theorem reset_rateSolution {q z : ℝ} (hq : 0 ≤ q) (hz : 0 < z) (f : I → ℝ) :
    (resetGenerator q hq).rateSolution z f = resetSolution q z f := by
  have hden : z + q ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hz hq)
  have hsol : (resetGenerator q hq).shifted z *ᵥ resetSolution q z f = f := by
    ext i
    rw [Generator.shifted, Matrix.sub_mulVec, Matrix.diagonal_const_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reset_mul,
      resetSolution_mean, resetSolution]
    field_simp
    ring
  calc
    _ = ((resetGenerator q hq).shifted z)⁻¹ *ᵥ
        ((resetGenerator q hq).shifted z *ᵥ resetSolution q z f) := by
      rw [hsol]; rfl
    _ = _ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr ((resetGenerator q hq).shifted_det_ne_zero hz)),
        Matrix.one_mulVec]

/-- The exact resolvent for a reset to the uniform option law, at any
positive filter rate. This is computed from the actual finite inverse. -/
theorem reset_resolvent {q z : ℝ} (hq : 0 ≤ q) (hz : 0 < z) (i j : I) :
    (resetGenerator q hq).resolvent z i j =
      (if i = j then z / (z + q) else 0) + q / (z + q) / (Fintype.card I : ℝ) := by
  have hh : ((resetGenerator q hq).shifted z)⁻¹ i j =
      resetSolution q z (Pi.single j 1) i := by
    have hh := congrFun (reset_rateSolution hq hz (Pi.single j 1)) i
    simpa [Generator.rateSolution, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
      using hh
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : z + q ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hz hq)
  change z * ((resetGenerator q hq).shifted z)⁻¹ i j = _
  rw [hh]
  simp only [resetSolution, mean_single]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hz.ne', hd, hc] <;> ring

end
end MindFormal.A617Choice.Training
