import MindFormal.Tools.A617Judgment.EpisodeFiniteCorner

set_option linter.style.header false

/-! The paired episode generator is constructed from its two positive
rates. Its invariant occupancy and resolvent are conclusions. -/
namespace MindFormal.A652Semantic
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators NNReal

def pairProjection : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ if i.val / 2 = j.val / 2 then 1/2 else 0

def allProjection : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ ↦ 1/4

def groupedMatrix (fast slow : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fast • (pairProjection - 1) + slow • (allProjection - 1)

def groupedGenerator {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    Generator (Fin 4) where
  Q := groupedMatrix fast slow
  off_nonneg := by
    intro i j hij
    simp only [groupedMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, allProjection]
    have hp : 0 ≤ pairProjection i j := by unfold pairProjection; split_ifs <;> norm_num
    positivity
  row_zero := by
    intro i
    fin_cases i <;>
      norm_num [groupedMatrix, pairProjection, allProjection, Matrix.one_apply,
        Fin.sum_univ_succ] <;> ring

theorem grouped_irreducible {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    (groupedGenerator hf hs).Irreducible := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    change 0 < groupedMatrix fast slow i j
    simp only [groupedMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, allProjection]
    have hp : 0 ≤ pairProjection i j := by unfold pairProjection; split_ifs <;> norm_num
    positivity

theorem grouped_stationary {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    (fun _ : Fin 4 ↦ (1/4 : ℝ)) ᵥ* (groupedGenerator hf hs).Q = 0 := by
  ext i
  fin_cases i <;>
    norm_num [Generator.Q, groupedGenerator, groupedMatrix, pairProjection, allProjection,
      Matrix.vecMul, dotProduct, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

theorem grouped_rate_cap {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (i : Fin 4) : -(fast+slow) ≤ (groupedGenerator hf hs).Q i i := by
  fin_cases i <;>
    norm_num [groupedGenerator, groupedMatrix, pairProjection, allProjection,
      Matrix.one_apply] <;> linarith

def groupedResolvent (fast slow z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  allProjection + (z/(z+slow)) • (pairProjection-allProjection) +
    (z/(z+slow+fast)) • (1-pairProjection)

set_option maxHeartbeats 800000 in
-- Expanding sixteen rational matrix entries exceeds the default heartbeat budget.
theorem grouped_resolvent {fast slow z : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (hz : 0 < z) :
    (groupedGenerator hf hs).resolvent z = groupedResolvent fast slow z := by
  have hzs : z+slow ≠ 0 := ne_of_gt (by linarith)
  have hzsf : z+slow+fast ≠ 0 := ne_of_gt (by linarith)
  let G := groupedGenerator hf hs
  have he : G.shifted z * groupedResolvent fast slow z = z • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Generator.shifted, groupedGenerator, groupedMatrix, groupedResolvent,
        pairProjection, allProjection, Matrix.mul_apply, Matrix.diagonal,
        Matrix.one_apply, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  have hi := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ ↦ (G.shifted z)⁻¹ * A) he
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (G.shifted_det_ne_zero hz)), Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hi
  exact hi.symm

def pairedGenerator : Generator (Fin 4) :=
  groupedGenerator (fast := 1000000) (slow := 1/1000000) (by norm_num) (by norm_num)

theorem paired_irreducible : pairedGenerator.Irreducible :=
  grouped_irreducible (by norm_num) (by norm_num)

theorem paired_stationary : (fun _ : Fin 4 ↦ (1/4 : ℝ)) ᵥ* pairedGenerator.Q = 0 :=
  grouped_stationary (by norm_num) (by norm_num)

theorem paired_rate_cap (i : Fin 4) : -(1000001 : ℝ) ≤ pairedGenerator.Q i i := by
  have h := grouped_rate_cap (fast := 1000000) (slow := 1/1000000)
    (by norm_num) (by norm_num) i
  change -(1000000+(1/1000000 : ℝ)) ≤ pairedGenerator.Q i i at h
  linarith

/-- Finite rates, with a strict entrywise projection gap. Neither a
zero between-pair rate nor an infinite within-pair rate is installed. -/
theorem paired_resolvent_gap (i j : Fin 4) :
    |pairedGenerator.resolvent 1 i j - pairProjection i j| < (1/100000 : ℝ) := by
  have hr := grouped_resolvent (fast := 1000000) (slow := 1/1000000)
    (z := 1) (by norm_num) (by norm_num) (by norm_num)
  change |(groupedGenerator (by norm_num : (0 : ℝ) < 1000000)
    (by norm_num : (0 : ℝ) < 1/1000000)).resolvent 1 i j - _| < _
  rw [hr]
  fin_cases i <;> fin_cases j <;>
    norm_num [groupedResolvent, pairProjection, allProjection, Matrix.one_apply]

end
end MindFormal.A652Semantic
