import MindFormal.Tools.A617Choice.TrainingCorrectorLinear

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Tuning
noncomputable section
open Matrix Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

def parameters (ε : ℝ) (η : Fin 2 → ℝ) (t : ℝ) : Block :=
  ⟨1 - t, t ^ 4, fun b ↦ t ^ 4 * η b, 1, 1, ε, 1 / t⟩

def force0 (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ) :
    Slow d → Quadratic (Fin d)
  | .inl (i, j) => ε • RSpoly j (fun s ↦ requested s i) + RXpoly j i
  | .inr (i, b) => η b • RSpoly i (reward b)

def force1 : Slow d → Quadratic (Fin d)
  | .inl (i, j) => -RXpoly j i
  | .inr _ => 0

def coefficient0 (η : Fin 2 → ℝ) : Slow d → Slow d → Quadratic (Fin d)
  | .inl (i, j), .inl (k, l) => if k = i ∧ l = j then Xpoly i else 0
  | .inl (i, j), .inr (k, b) => if k = i ∧ b = 0 then - RSpoly j (fun s ↦ requested s i) else 0
  | .inr _, .inl _ => 0
  | .inr (i, b), .inr (j, c) => if c = b then (-η b) • RXpoly i j + (2 * η b) • RRpoly i j else 0

def coefficient1 : Slow d → Slow d → Quadratic (Fin d)
  | .inl (i, j), .inl (k, l) => if k = i then RXpoly j l - (if l = j then Xpoly i else 0) else 0
  | _, _ => 0

def force (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ) (t : ℝ) (c : Slow d) :=
  force0 ε η reward c + t • force1 c

def coefficient (η : Fin 2 → ℝ) (t : ℝ) (c k : Slow d) :=
  coefficient0 η c k + t • coefficient1 c k

theorem force_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (reward : Fin 2 → Fin d → ℝ) (c : Slow d) :
    (parameters ε η t).force reward c = t ^ 4 • force ε η reward t c := by
  have hh : (1 - (1 - t)) * (1 / t) = 1 := by field_simp; ring
  rcases c with ⟨i, j⟩|⟨i, b⟩
  · simp only [Block.force, Block.rowRate, Block.unitParameters, SlowParameters.force,
      parameters, one_mul]
    rw [show (1 - (1 - t)) * (1 / t) * ε = ε by rw [hh, one_mul]]
    simp only [force, force0, force1]
    module
  · simp only [Block.force, Block.rowRate, Block.unitParameters, SlowParameters.force,
      parameters, one_smul, force, force0, force1, smul_zero, add_zero, smul_smul]

theorem coefficient_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (c k : Slow d) :
    (parameters ε η t).coefficient c k = t ^ 4 • coefficient η t c k := by
  have hh : -((1 - (1 - t)) * (1 / t)) = (-1 : ℝ) := by field_simp; ring
  rcases c with ⟨i, j⟩|⟨i, b⟩ <;> rcases k with ⟨k, l⟩|⟨k, c⟩
  · simp only [Block.coefficient, Block.rowRate, Block.unitParameters, SlowParameters.coefficient,
      parameters, one_mul, coefficient, coefficient0, coefficient1]
    split_ifs <;> simp_all only [and_self, not_true_eq_false] <;> module
  · simp only [Block.coefficient, Block.rowRate, Block.unitParameters, SlowParameters.coefficient,
      parameters, one_mul, neg_mul, coefficient, coefficient0, coefficient1]
    rw [hh]
    split_ifs <;> module
  · simp only [Block.coefficient, Block.rowRate, SlowParameters.coefficient,
      parameters, coefficient, coefficient0, coefficient1, smul_zero, add_zero]
  · simp only [Block.coefficient, Block.rowRate, Block.unitParameters, SlowParameters.coefficient,
      parameters, coefficient, coefficient0, coefficient1]
    split_ifs <;> norm_num
    all_goals module

def polynomial0 (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ) : Block.Atom d → Quadratic
    (Fin d)
  | .inl c => force0 ε η reward c
  | .inr (c, k) => coefficient0 η c k

def polynomial1 : Block.Atom d → Quadratic (Fin d)
  | .inl c => force1 c
  | .inr (c, k) => coefficient1 c k

def polynomial (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ) (t : ℝ) (h : Block.Atom d) :=
  polynomial0 ε η reward h + t • polynomial1 h

theorem polynomial_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (reward : Fin 2 → Fin d → ℝ) (h : Block.Atom d) :
    (parameters ε η t).polynomial reward h = t ^ 4 • polynomial ε η reward t h := by
  rcases h with c|⟨c, k⟩
  · exact force_scaled ht ε η reward c
  · exact coefficient_scaled ht ε η c k

def averagedForce (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A t : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.average Q π 1 1 A (force ε η reward t c)

def averagedCoefficient (η : Fin 2 → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ)
    (A t : ℝ) : Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.average Q π 1 1 A (coefficient η t c k)

theorem averagedForce_continuous (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) :
    Continuous (averagedForce ε η reward Q π A) := by
  unfold averagedForce force
  simp_rw [Quadratic.average_add, Quadratic.average_smul]
  fun_prop

theorem averagedCoefficient_continuous (η : Fin 2 → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) :
    Continuous (averagedCoefficient η Q π A) := by
  unfold averagedCoefficient coefficient
  simp_rw [Quadratic.average_add, Quadratic.average_smul]
  fun_prop

theorem averagedForce_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) :
    (parameters ε η t).averagedForce reward Q π 1 A = t ^ 4 • averagedForce ε η reward Q π A t := by
  funext c
  change Quadratic.average Q π 1 1 A ((parameters ε η t).force reward c) =
    t ^ 4 * Quadratic.average Q π 1 1 A (force ε η reward t c)
  rw [force_scaled ht, Quadratic.average_smul]

theorem averagedCoefficient_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) :
    (parameters ε η t).averagedCoefficient Q π 1 A = t ^ 4 • averagedCoefficient η Q π A t := by
  funext c k
  change Quadratic.average Q π 1 1 A ((parameters ε η t).coefficient c k) =
    t ^ 4 * Quadratic.average Q π 1 1 A (coefficient η t c k)
  rw [coefficient_scaled ht, Quadratic.average_smul]

end
end MindFormal.A617Choice.Training.Tuning
