import MindFormal.Tools.A695LogicPaper.InferenceEpisodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Star
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators

/-- Ordinary two-stage episodes: rare u, equally frequent outcomes,
positive finite antecedent and outcome dwell rates. -/
def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1/100000000,0,1/200000000,1/200000000;
     0,-1/100000000,1/200000000,1/200000000;
     9999/100000000,1/100000000,-1/10000,0;
     9999/100000000,1/100000000,0,-1/10000]

def generator : Generator (Fin 4) where
  Q := matrix
  off_nonneg := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [matrix] at *
  row_zero := by intro i; fin_cases i <;> norm_num [matrix,Fin.sum_univ_succ]

def occupancy : Fin 4 → ℝ := ![9999/10001,1/10001,1/20002,1/20002]

theorem irreducible : generator.Irreducible := by
  intro i j
  change Relation.ReflTransGen (fun a b ↦ 0 < matrix a b) i j
  fin_cases i <;> fin_cases j <;>
    solve
    | exact Relation.ReflTransGen.refl
    | apply Relation.ReflTransGen.single; norm_num [matrix]
    | apply Relation.ReflTransGen.trans (b := 0) <;>
        apply Relation.ReflTransGen.single <;> norm_num [matrix]
    | apply Relation.ReflTransGen.trans (b := 2) <;>
        apply Relation.ReflTransGen.single <;> norm_num [matrix]

theorem stationary : occupancy ᵥ* generator.Q=0 := by
  ext i
  fin_cases i <;> norm_num [Matrix.vecMul,generator,matrix,occupancy,Fin.sum_univ_succ]

theorem occupancy_sum : ∑ i,occupancy i=1 := by norm_num [occupancy,Fin.sum_univ_succ]

theorem occupancy_pos (i : Fin 4) : 0 < occupancy i := by fin_cases i <;> norm_num [occupancy]

theorem rate_cap (i : Fin 4) : -(1:ℝ) ≤ generator.Q i i := by
  fin_cases i <;> norm_num [generator,matrix]

def resolvent : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3333666700003333/3333666733336667,1/10001000200010001,1/200020002,1/200020002;
     3333/3333666733336667,10001000100000001/10001000200010001,1/200020002,1/200020002;
     3333/33336667,1/100010001,2000200020001/2000400040002,1/2000400040002;
     3333/33336667,1/100010001,1/2000400040002,2000200020001/2000400040002]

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

def signal : ℝ := 9999/100000000

def leading : Matrix (Fin 4) (Fin 4) ℝ :=
  !![99999999/100000000,0,0,0;
     0,99999999/100000000,0,0;
     signal,0,9999/10000,0;
     signal,0,0,9999/10000]

theorem learned_entry (i j : Fin 4) :
    occupancy j*generator.resolvent 1 j i/occupancy i=resolvent i j := by
  rw [resolvent_formula]
  fin_cases i <;> fin_cases j <;> norm_num [occupancy,resolvent]

theorem leading_nonneg (i j : Fin 4) : 0 ≤ leading i j := by
  fin_cases i <;> fin_cases j <;> norm_num [leading,signal]

theorem leading_row (i : Fin 4) : ∑ j,leading i j ≤ 1 := by
  fin_cases i <;> norm_num [leading,signal,Fin.sum_univ_succ]

theorem omitted_row (i : Fin 4) : ∑ j,|resolvent i j-leading i j| ≤ 3/100000000 := by
  fin_cases i <;> norm_num [resolvent,leading,signal,Fin.sum_univ_succ]

end
end MindFormal.A695LogicPaper.Star
