import MindFormal.Tools.A617Choice.TrainingComputedValue
import MindFormal.Tools.A617Choice.TrainingTuningBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

namespace Block
variable (P : Training.Block)

theorem reference_coordinate_bound (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (c : Slow d) :
    |P.reference reward Q π ν A t c| ≤ referenceCeiling
      (P.averagedCoefficient Q π ν A) (P.averagedForce reward Q π ν A) T := by
  exact (norm_le_pi_norm (P.reference reward Q π ν A t) c).trans
    (reference_norm_le _ _ hT t ht)

/-- Unoffered primary and background banks vanish only in the computed
reference. Their coordinates and innovations remain in the actual mind. -/
theorem reference_value_extra (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A t : ℝ)
    (i : Fin (d + 3)) (hi : ¬ i.val < d) (b : Fin 2) :
    P.reference reward Q π ν A t (.inr (i, b)) = 0 := by
  have hf : P.averagedForce reward Q π ν A (.inr (i, b)) = 0 := by
    simp only [averagedForce, force, rowRate, unitParameters, SlowParameters.force,
      RSpoly, hi, dite_false, smul_zero]
    exact (Quadratic.averageMap Q π ν P.rate A).map_zero
  have hM (c : Slow d) : P.averagedCoefficient Q π ν A (.inr (i, b)) c = 0 := by
    rcases c with ⟨j, k⟩|⟨j, c⟩
    · change Quadratic.average Q π ν P.rate A (_ • (0 : Quadratic (Fin d))) = 0
      rw [smul_zero]
      exact (Quadratic.averageMap Q π ν P.rate A).map_zero
    · simp only [averagedCoefficient, coefficient, rowRate, unitParameters,
        SlowParameters.coefficient, RXpoly, RRpoly, hi, dite_false, smul_zero, add_zero,
        ite_self]
      exact (Quadratic.averageMap Q π ν P.rate A).map_zero
  have hd (s : ℝ) : HasDerivAt
      (fun r ↦ P.reference reward Q π ν A r (.inr (i, b))) 0 s := by
    have hh := hasDerivAt_pi.mp (matrixLearningCoordinates_ode
      (P.averagedCoefficient Q π ν A) 1 (P.averagedForce reward Q π ν A) s)
      (.inr (i, b))
    simpa only [one_smul, Pi.sub_apply, hf, Matrix.mulVec, dotProduct, hM, zero_mul,
      Finset.sum_const_zero, sub_self, reference] using hh
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa only [P.reference_zero, Pi.zero_apply] using he

end Block

theorem unit_filter_bounds {q : ℝ} (hq : 0 ≤ q) :
    filterF q 1 1 / filterG q 1 1 ∈ Icc (0 : ℝ) 1 ∧
      filterG q 1 1 ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < 1 + q := by positivity
  have hF : 0 < filterF q 1 1 := by unfold filterF; positivity
  have hG : 0 < filterG q 1 1 := by unfold filterG; positivity
  have hFG : filterF q 1 1 ≤ filterG q 1 1 := by
    unfold filterG
    nlinarith [mul_nonneg hF.le hq]
  have hG1 : filterG q 1 1 ≤ 1 := by
    unfold filterG filterF
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos h1 h1)).2
    nlinarith [sq_nonneg q]
  exact ⟨⟨div_nonneg hF.le hG.le, (div_le_one hG).2 hFG⟩, hG.le, hG1⟩

end
end MindFormal.A617Choice.Training
