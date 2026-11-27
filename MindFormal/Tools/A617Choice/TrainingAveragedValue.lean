import MindFormal.Tools.A617Choice.TrainingBlock
import MindFormal.Tools.A617Choice.TrainingMoments
import MindFormal.Tools.A617Choice.TrainingReference
import Mathlib.Analysis.ODE.ExistUnique

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem sum_expand (f : Fin d → ℝ) (v : Fin (d + 3) → ℝ) :
    (∑ j, expand f j * v j) = ∑ j, f j * v (j.castAdd 3) := by
  rw [Fin.sum_univ_add]
  simp only [expand, Fin.val_castAdd, Fin.isLt, dite_true, Fin.val_natAdd]
  have hn (j : Fin 3) : ¬ d + j.val < d := by omega
  simp only [hn, dite_false, zero_mul, Finset.sum_const_zero, add_zero]

namespace Block
variable (P : Training.Block)

theorem averaged_value_force {q ν A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < P.rate)
    (reward : Fin 2 → Fin d → ℝ) (i : Fin d) (b : Fin 2) :
    P.averagedForce reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A
      (.inr (i.castAdd 3, b)) =
      P.η b * A / (d : ℝ) * (mean (reward b) + filterF q ν P.rate * (reward b i - mean (reward
        b))) := by
  simp only [averagedForce, force, rowRate, unitParameters, SlowParameters.force, RSpoly,
    Fin.val_castAdd, Fin.isLt, dite_true, Quadratic.average_smul, one_mul]
  have hh := reset_average_r (I := Fin d) (A := A) hq hν hrate i (reward b)
  simp only [Fintype.card_fin] at hh
  rw [hh]
  ring

theorem averaged_value_relation {q ν A : ℝ} (hq : 0 ≤ q) (i : Fin (d + 3)) (b : Fin 2)
    (j k : Fin (d + 3)) :
    P.averagedCoefficient (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A
      (.inr (i, b)) (.inl (j, k)) = 0 := by
  change Quadratic.average _ _ _ _ _ (_ • (0 : Quadratic (Fin d))) = 0
  rw [smul_zero]
  exact (Quadratic.averageMap (resetGenerator q hq) (fun _ : Fin d ↦ 1 / (d : ℝ)) ν P.rate
    A).map_zero

theorem averaged_value_coefficient {q ν A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < P.rate)
    (i : Fin d) (j : Fin (d + 3)) (b c : Fin 2) :
    P.averagedCoefficient (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A
      (.inr (i.castAdd 3, b)) (.inr (j, c)) =
      if c = b then expand (fun j ↦ P.η b / P.τ * A ^ 2 / (d : ℝ) *
        (filterG q ν P.rate * (if i = j then 1 else 0) + (1 - filterG q ν P.rate) / (d : ℝ))) j
          else 0 := by
  by_cases hcb : c = b
  · subst c
    by_cases hj : j.val < d
    · let j' : Fin d := ⟨j.val, hj⟩
      have he : j = j'.castAdd 3 := Fin.ext rfl
      rw [he]
      simp only [averagedCoefficient, coefficient, rowRate, unitParameters,
        SlowParameters.coefficient, ite_true, RXpoly, RRpoly, expand, Fin.val_castAdd,
        Fin.isLt, dite_true, Quadratic.average_smul, Quadratic.average_add, one_mul,
        neg_mul, one_div]
      have hh := reset_second_moments (I := Fin d) (A := A) hq hν hrate i j'
      simp only [Fintype.card_fin, one_div] at hh
      rw [hh.1, hh.2]
      ring
    · simp only [averagedCoefficient, coefficient, rowRate, unitParameters,
        SlowParameters.coefficient, ite_true, RXpoly, RRpoly, expand, Fin.val_castAdd,
        Fin.isLt, dite_true, hj, dite_false, smul_zero, add_zero]
      exact (Quadratic.averageMap (resetGenerator q hq) (fun _ : Fin d ↦ 1 / (d : ℝ)) ν P.rate
        A).map_zero
  · simp only [averagedCoefficient, coefficient, rowRate, unitParameters,
      SlowParameters.coefficient, hcb, ite_false, smul_zero]
    exact (Quadratic.averageMap (resetGenerator q hq) (fun _ : Fin d ↦ 1 / (d : ℝ)) ν P.rate
      A).map_zero

theorem averaged_value_mul {q ν A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < P.rate)
    (v : Slow d → ℝ) (i : Fin d) (b : Fin 2) :
    (P.averagedCoefficient (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) ν A *ᵥ v)
      (.inr (i.castAdd 3, b)) =
      P.η b / P.τ * A ^ 2 / (d : ℝ) *
        (mean (fun j : Fin d ↦ v (.inr (j.castAdd 3, b))) +
          filterG q ν P.rate * (v (.inr (i.castAdd 3, b)) -
            mean (fun j : Fin d ↦ v (.inr (j.castAdd 3, b))))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    P.averaged_value_relation hq, zero_mul, Finset.sum_const_zero, zero_add,
    P.averaged_value_coefficient hq hν hrate, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_expand]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [mul_assoc]
  rw [ ← Finset.mul_sum]
  unfold mean
  simp only [Fintype.card_fin]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,  ← Finset.mul_sum]
  ring

end Block
end
end MindFormal.A617Choice.Training
