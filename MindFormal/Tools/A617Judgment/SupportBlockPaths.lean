import MindFormal.Tools.A617Judgment.SupportBlockComparison
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.SlowParameters
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : SlowParameters) (reward : Fin 2 → Fin d → ℝ)

omit [NeZero d]

def forcePath (ν A : ℝ) (world : ℝ → Fin d) (t : ℝ) : Slow d → ℝ :=
  P.instantaneousForce reward (world t) (fun i ↦ baselineX ν A world i t)
    (fun i ↦ baselineR ν P.rate A world i t)

def coefficientPath (ν A : ℝ) (world : ℝ → Fin d) (t : ℝ) : Matrix (Slow d) (Slow d) ℝ :=
  P.instantaneousCoefficient (world t) (fun i ↦ baselineX ν A world i t)
    (fun i ↦ baselineR ν P.rate A world i t)

theorem forcePath_integrable (ν A : ℝ) (world : ℝ → Fin d)
    (hm : ∀ i, MeasurableSet {t | world t=i}) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (P.forcePath reward ν A world) volume 0 T := by
  apply intervalIntegrable_of_eval
  intro c
  exact Quadratic.switching_path_integrable (P.force reward c) ν P.rate A world hm hT

theorem coefficientPath_integrable (ν A : ℝ) (world : ℝ → Fin d)
    (hm : ∀ i, MeasurableSet {t | world t=i}) {T : ℝ} (hT : 0 ≤ T) (i j : Slow d) :
    IntervalIntegrable (fun t ↦ P.coefficientPath ν A world t i j) volume 0 T :=
  Quadratic.switching_path_integrable (P.coefficient i j) ν P.rate A world hm hT

theorem coefficientPath_reference_integrable (Q : Generator (Fin d)) (π : Fin d → ℝ)
    (ν A : ℝ) (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t=i})
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ P.coefficientPath ν A world t *ᵥ
      P.reference reward Q π ν A t) volume 0 T := by
  have hv : Continuous (P.reference reward Q π ν A) := matrixLearningCoordinates_continuous _ _ _
  apply intervalIntegrable_of_eval
  intro i
  convert (IntervalIntegrable.sum Finset.univ (fun j _ ↦
    (P.coefficientPath_integrable ν A world hm hT i j).mul_continuousOn
      ((continuous_apply j).comp hv).continuousOn)) using 1
  funext s
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Function.comp_apply]

def forcePrefix (J : Atom d → ℝ) : ℝ := ‖fun c : Slow d ↦ J (.inl c)‖
def coefficientPrefix (J : Atom d → ℝ) : Matrix (Slow d) (Slow d) ℝ :=
  fun i j ↦ J (.inr (i,j))

theorem force_centered_prefix (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ)
    (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t=i})
    {T : ℝ} (_hT : 0 ≤ T) (J : Atom d → ℝ)
    (hp : ∀ h t, t ∈ Icc 0 T →
      |∫ s in 0..t, P.centeredPolynomial reward Q π ν A world h s| ≤ J h) :
    ∀ t ∈ Icc 0 T,
      ‖∫ s in 0..t,P.forcePath reward ν A world s-P.averagedForce reward Q π ν A‖ ≤
        forcePrefix J := by
  intro t ht
  have hi : IntervalIntegrable (fun s ↦ P.forcePath reward ν A world s-
      P.averagedForce reward Q π ν A) volume 0 t :=
    (P.forcePath_integrable reward ν A world hm ht.1).sub intervalIntegrable_const
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro c
  rw [intervalIntegral_eval hi,Real.norm_eq_abs]
  exact (hp (.inl c) t ht).trans ((le_abs_self _).trans (by
    simpa only [forcePrefix,Real.norm_eq_abs] using
      norm_le_pi_norm (fun c : Slow d ↦ J (.inl c)) c))

end
end MindFormal.A617Judgment.SupportLearning.SlowParameters
