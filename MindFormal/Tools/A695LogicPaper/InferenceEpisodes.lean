import MindFormal.Tools.A617Judgment.EpisodeFiniteCorner

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators

/-- LG1.16 with both dwell rates ten and the printed conditional frequencies. -/
def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-10,0,15/2,5/2; 0,-10,1,9; 6,4,-10,0; 6,4,0,-10]

def generator : Generator (Fin 4) where
  Q := matrix
  off_nonneg := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [matrix] at *
  row_zero := by
    intro i
    fin_cases i <;> norm_num [matrix,Fin.sum_univ_succ]

def occupancy : Fin 4 → ℝ := ![3/10,1/5,49/200,51/200]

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

theorem occupancy_sum : ∑ i,occupancy i=1 := by
  norm_num [occupancy,Fin.sum_univ_succ]

theorem occupancy_pos (i : Fin 4) : 0 < occupancy i := by
  fin_cases i <;> norm_num [occupancy]

theorem rate_cap (i : Fin 4) : -(10:ℝ) ≤ generator.Q i i := by
  fin_cases i <;> norm_num [generator,matrix]

def resolvent : Matrix (Fin 4) (Fin 4) ℝ :=
  !![27/77,40/231,185/726,375/1694;
     20/77,61/231,73/363,233/847;
     2/7,4/21,10/33,17/77;
     2/7,4/21,7/33,24/77]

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

def receiver : Fin 4 → Fin 4 := ![2,1,0,3]
def premise : Fin 4 → Fin 4 := ![0,3,2,1]
def link : Fin 4 → ℝ := ![1850/5929,17/70,7/30,9320/43197]
def cut : Fin 3 → ℝ := ![3/10,5/21,9/40]

theorem learned_link (i : Fin 4) :
    occupancy (premise i)*generator.resolvent 1 (premise i) (receiver i)/
      occupancy (receiver i)=link i := by
  rw [resolvent_formula]
  fin_cases i <;> norm_num [occupancy,resolvent,receiver,premise,link]

theorem ordering : link 0>cut 0 ∧ cut 0>link 1 ∧ link 1>cut 1 ∧
    cut 1>link 2 ∧ link 2>cut 2 ∧ cut 2>link 3 := by
  norm_num [link,cut]

theorem cut_pos (j : Fin 3) : 0 < cut j := by
  fin_cases j <;> norm_num [cut]

theorem ratio_margin (i : Fin 4) (j : Fin 3) :
    (1/50:ℝ) ≤ |link i/cut j-1| := by
  fin_cases i <;> fin_cases j <;> norm_num [link,cut]

theorem ratio_sign (i : Fin 4) (j : Fin 3) :
    1 < link i/cut j ↔ i.val ≤ j.val := by
  fin_cases i <;> fin_cases j <;> norm_num [link,cut]

end
end MindFormal.A695LogicPaper.Inferences
