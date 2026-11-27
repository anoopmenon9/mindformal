import MindFormal.Tools.A695LogicPaper.InferenceEpisodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Pair
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators

/-- Received episodes mix rapidly within pairs and slowly across pairs. -/
def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-20000000000000003/400000000,1/400000000,20000000000000001/400000000,1/400000000;
     1/400000000,-20000000000000003/400000000,1/400000000,20000000000000001/400000000;
     20000000000000001/400000000,1/400000000,-20000000000000003/400000000,1/400000000;
     1/400000000,20000000000000001/400000000,1/400000000,-20000000000000003/400000000]

def generator : Generator (Fin 4) where
  Q := matrix
  off_nonneg := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [matrix] at *
  row_zero := by intro i; fin_cases i <;> norm_num [matrix,Fin.sum_univ_succ]

def occupancy : Fin 4 → ℝ := ![1/4,1/4,1/4,1/4]

theorem irreducible : generator.Irreducible := by
  intro i j
  by_cases hij : i=j
  · exact hij ▸ Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    fin_cases i <;> fin_cases j <;> norm_num [generator,matrix] at *

theorem stationary : occupancy ᵥ* generator.Q=0 := by
  ext i
  fin_cases i <;> norm_num [Matrix.vecMul,generator,matrix,occupancy,Fin.sum_univ_succ]

theorem occupancy_sum : ∑ i,occupancy i=1 := by norm_num [occupancy,Fin.sum_univ_succ]

theorem occupancy_pos (i : Fin 4) : 0 < occupancy i := by fin_cases i <;> norm_num [occupancy]

theorem rate_cap (i : Fin 4) : -(100000000:ℝ) ≤ generator.Q i i := by
  fin_cases i <;> norm_num [generator,matrix]

def resolvent : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2000000050000000500000001/4000000080000000800000004,1/400000004,
     2000000010000000100000001/4000000080000000800000004,1/400000004;
     1/400000004,2000000050000000500000001/4000000080000000800000004,1/400000004,
     2000000010000000100000001/4000000080000000800000004;
     2000000010000000100000001/4000000080000000800000004,1/400000004,
     2000000050000000500000001/4000000080000000800000004,1/400000004;
     1/400000004,2000000010000000100000001/4000000080000000800000004,1/400000004,
     2000000050000000500000001/4000000080000000800000004]

theorem resolvent_formula : generator.resolvent 1=resolvent := by
  have he : generator.shifted 1*resolvent=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Generator.shifted,generator,matrix,resolvent,Matrix.mul_apply,
        Matrix.diagonal,Matrix.one_apply,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦
    (generator.shifted 1)⁻¹*M) he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (generator.shifted_det_ne_zero (by norm_num))),
    Matrix.one_mul,Matrix.mul_one] at hi
  simpa only [Generator.resolvent,one_smul] using hi.symm

def signal : ℝ := 1/2
def diagonal : ℝ := 1/2
def predecessor : Fin 4 → Fin 4 := ![2,3,0,1]

def leading : Matrix (Fin 4) (Fin 4) ℝ :=
  !![diagonal,0,signal,0; 0,diagonal,0,signal;
     signal,0,diagonal,0; 0,signal,0,diagonal]

theorem learned_entry (i j : Fin 4) :
    occupancy j*generator.resolvent 1 j i/occupancy i=resolvent j i := by
  rw [resolvent_formula]
  fin_cases i <;> fin_cases j <;> norm_num [occupancy,resolvent]

theorem leading_nonneg (i j : Fin 4) : 0 ≤ leading i j := by
  fin_cases i <;> fin_cases j <;> norm_num [leading,signal,diagonal]

theorem leading_row (i : Fin 4) : ∑ j,leading i j ≤ 1 := by
  fin_cases i <;> norm_num [leading,signal,diagonal,Fin.sum_univ_succ]

theorem omitted_row (i : Fin 4) : ∑ j,|resolvent j i-leading i j| ≤ 3/100000000 := by
  fin_cases i <;> norm_num [resolvent,leading,signal,diagonal,Fin.sum_univ_succ]

end
end MindFormal.A695LogicPaper.Pair
