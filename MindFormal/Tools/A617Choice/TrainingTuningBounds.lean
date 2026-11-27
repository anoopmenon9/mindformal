import MindFormal.Tools.A617Choice.TrainingTuning

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Tuning
noncomputable section
open Matrix Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

def corrector0 (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) (h : Block.Atom d) :=
  Quadratic.normalizedSolution Q π 1 1 A (polynomial0 ε η reward h)

def corrector1 (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) (h : Block.Atom d) :=
  Quadratic.normalizedSolution Q π 1 1 A (polynomial1 h)

def correctorBound (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A t : ℝ) (h : Block.Atom d) : ℝ :=
  Quadratic.bound (corrector0 ε η reward Q π A h + t • corrector1 Q π A h) A

theorem correctorBound_continuous (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (A : ℝ) (h : Block.Atom d) :
    Continuous fun t ↦ correctorBound ε η reward Q π A t h := by
  apply Corrector.bound_continuous
  all_goals intros; simp only [Quadratic.add_c, Quadratic.add_x, Quadratic.add_r,
    Quadratic.add_xx, Quadratic.add_rx, Quadratic.add_rr, Quadratic.smul_c, Quadratic.smul_x,
    Quadratic.smul_r, Quadratic.smul_xx, Quadratic.smul_rx, Quadratic.smul_rr,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

theorem correctorBound_scaled {t : ℝ} (ht : t ≠ 0) (ε : ℝ) (η : Fin 2 → ℝ)
    (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d)) (π : Fin d → ℝ)
    (A : ℝ) (h : Block.Atom d) :
    (parameters ε η t).correctorBound reward Q π 1 A h =
      t ^ 4 * correctorBound ε η reward Q π A t h := by
  unfold Block.correctorBound
  rw [polynomial_scaled ht, Corrector.normalized_smul, Corrector.bound_smul,
    abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
  congr 1
  unfold polynomial correctorBound corrector0 corrector1
  rw [Corrector.normalized_add, Corrector.normalized_smul]
  rfl

theorem rowBound_smul {I : Type*} [Fintype I] (A : Matrix I I ℝ) (a : ℝ) :
    rowBound (a • A) = |a| * rowBound A := by
  unfold rowBound
  rw [show (fun i ↦ ∑ j, |(a • A) i j|) = |a| • (fun i ↦ ∑ j, |A i j|) by
    funext i
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Pi.smul_apply, Finset.mul_sum]]
  simp only [norm_smul, Real.norm_eq_abs, abs_abs]

theorem referenceCeiling_scaled {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (f : I → ℝ) {a : ℝ} (ha : 0 < a) :
    referenceCeiling (a • M) (a • f) (1 / a) = referenceCeiling M f 1 := by
  unfold referenceCeiling
  rw [rowBound_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have he : a * rowBound M * (1 / a) = rowBound M := by field_simp
  rw [he]
  field_simp

theorem weightedCeiling_scaled {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (f : I → ℝ) {a : ℝ} (ha : 0 < a) :
    weightedCeiling (a • M) (a • f) (1 / a) = weightedCeiling M f 1 := by
  unfold weightedCeiling variationCeiling
  rw [referenceCeiling_scaled M f ha, rowBound_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  field_simp

end
end MindFormal.A617Choice.Training.Tuning
