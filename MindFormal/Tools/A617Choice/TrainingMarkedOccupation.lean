import MindFormal.Tools.A617Choice.TrainingMarkedBlock

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Marked
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The delivered mark contains its cue and both actual outcome amounts.
The complete native bank still has d+3 contents. -/
structure Model (d k : ℕ) where
  parameters : Training.Block
  cue : Fin k → Fin d
  reward : Fin 2 → Fin k → ℝ

namespace Model
variable {d k : ℕ} (P : Model d k)

def force : Slow d → Quadratic (Fin k) := Marked.force P.parameters P.cue P.reward

def coefficient : Slow d → Slow d → Quadratic (Fin k) :=
  Marked.coefficient P.parameters P.cue

def averagedForce (Q : Generator (Fin k))
    (π : Fin k → ℝ) (ν A : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.average Q π ν P.parameters.rate A (P.force c)

def averagedCoefficient (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ) :
    Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.average Q π ν P.parameters.rate A (P.coefficient c k)

def reference (Q : Generator (Fin k))
    (π : Fin k → ℝ) (ν A : ℝ) (t : ℝ) : Slow d → ℝ :=
  matrixLearningCoordinates (P.averagedCoefficient Q π ν A) 1
    (P.averagedForce Q π ν A) t

theorem reference_zero (Q : Generator (Fin k))
    (π : Fin k → ℝ) (ν A : ℝ) : P.reference Q π ν A 0 = 0 := by
  simp [reference, matrixLearningCoordinates, matrixLearningRow]

theorem reference_integral (Q : Generator (Fin k))
    (π : Fin k → ℝ) (ν A t : ℝ) :
    P.reference Q π ν A t = ∫ s in 0..t,
      P.averagedForce Q π ν A -
        P.averagedCoefficient Q π ν A *ᵥ P.reference Q π ν A s := by
  simpa only [reference, one_smul] using matrixLearningCoordinates_integral
    (P.averagedCoefficient Q π ν A) 1 (P.averagedForce Q π ν A) t

def forcePath (ν A : ℝ) (world : ℝ → Fin k)
    (t : ℝ) : Slow d → ℝ :=
  fun c ↦ Quadratic.path (P.force c) ν P.parameters.rate A world (world t) t

def coefficientPath (ν A : ℝ) (world : ℝ → Fin k) (t : ℝ) :
    Matrix (Slow d) (Slow d) ℝ :=
  fun c k ↦ Quadratic.path (P.coefficient c k) ν P.parameters.rate A world (world t) t

theorem forcePath_integrable (ν A : ℝ)
    (world : ℝ → Fin k) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (P.forcePath ν A world) volume 0 T := by
  apply intervalIntegrable_of_eval
  intro c
  exact Quadratic.switching_path_integrable (P.force c) ν P.parameters.rate A world hm hT

theorem coefficientPath_integrable (ν A : ℝ) (world : ℝ → Fin k)
    (hm : ∀ i, MeasurableSet {t | world t = i}) {T : ℝ} (hT : 0 ≤ T) (c k : Slow d) :
    IntervalIntegrable (fun t ↦ P.coefficientPath ν A world t c k) volume 0 T :=
  Quadratic.switching_path_integrable (P.coefficient c k) ν P.parameters.rate A world hm hT

abbrev Atom (d : ℕ) := Slow d ⊕ (Slow d × Slow d)

def polynomial : Atom d → Quadratic (Fin k)
  | .inl c => P.force c
  | .inr (c, k) => P.coefficient c k

def correctorBound (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ) (h : Atom d) : ℝ :=
  Quadratic.bound (Quadratic.normalizedSolution Q π ν P.parameters.rate A (P.polynomial h)) A

def prefixAllowance (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ)
    (z : Atom d → ℝ) (h : Atom d) : ℝ :=
  2 * P.correctorBound Q π ν A h + z h

def occupationFailure (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A T : ℝ)
    (q : ℝ≥0) (z : Atom d → ℝ) : ℝ :=
  ∑ h, 16 * (q : ℝ) * (P.correctorBound Q π ν A h) ^ 2 * T / (z h) ^ 2

def centeredPolynomial (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ)
    (world : ℝ → Fin k) (h : Atom d) (t : ℝ) : ℝ :=
  Quadratic.path (P.polynomial h) ν P.parameters.rate A world (world t) t -
    Quadratic.average Q π ν P.parameters.rate A (P.polynomial h)

theorem centered_integrable (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ)
    (world : ℝ → Fin k) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (hT : 0 ≤ T) (h : Atom d) :
    IntervalIntegrable (P.centeredPolynomial Q π ν A world h) volume 0 T :=
  (Quadratic.switching_path_integrable (P.polynomial h) ν P.parameters.rate A world hm hT).sub
    intervalIntegrable_const

/-- One installed finite Dynkin event pays every affine block coordinate,
including both kind rows, using the actual reset clock. -/
theorem occupation_event [NeZero k] (Q : Generator (Fin k)) (hir : Q.Irreducible)
    (π : Fin k → ℝ) (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1) {ν A T : ℝ}
    (hν : 0 < ν) (hrate : 0 < P.parameters.rate) (hA : 0 ≤ A) (hT : 0 < T)
    (K : ℕ) (hK : T < K) (initial : Fin k)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (z : Atom d → ℝ) (hz : ∀ h, 0 < z h) :
    ∃ E : Set (Clock.Space (Fin k → Fin k)), MeasurableSet E ∧
      1 - min 1 (P.occupationFailure Q π ν A T q z) ≤
        (Clock.law q (Q.markLaw q hq hcap)).real E ∧
      ∀ ω ∈ E, Clock.Simple ω ∧ ∀ h t, t ∈ Icc 0 T →
        |∫ s in 0..t, P.centeredPolynomial Q π ν A (Clock.world ω K initial) h s| ≤
          P.prefixAllowance Q π ν A z h :=
  Quadratic.finite_occupation_event Q hir π hπ hπ1 (P.polynomial )
    hν hrate hA hT K hK initial q hq hcap z hz

theorem coefficient_reference_integrable (Q : Generator (Fin k)) (π : Fin k → ℝ)
    (ν A : ℝ) (world : ℝ → Fin k) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ P.coefficientPath ν A world t *ᵥ
      P.reference Q π ν A t) volume 0 T := by
  have hv : Continuous (P.reference Q π ν A) := matrixLearningCoordinates_continuous _ _ _
  apply intervalIntegrable_of_eval
  intro i
  convert (IntervalIntegrable.sum Finset.univ (fun j _ ↦
    (P.coefficientPath_integrable ν A world hm hT i j).mul_continuousOn
      ((continuous_apply j).comp hv).continuousOn)) using 1
  funext s
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Function.comp_apply]

def forcePrefix (J : Atom d → ℝ) : ℝ := ‖fun c : Slow d ↦ J (.inl c)‖
def coefficientPrefix (J : Atom d → ℝ) : Matrix (Slow d) (Slow d) ℝ :=
  fun i j ↦ J (.inr (i, j))

theorem force_centered_prefix (Q : Generator (Fin k)) (π : Fin k → ℝ) (ν A : ℝ)
    (world : ℝ → Fin k) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (J : Atom d → ℝ)
    (hp : ∀ h t, t ∈ Icc 0 T →
      |∫ s in 0..t, P.centeredPolynomial Q π ν A world h s| ≤ J h) :
    ∀ t ∈ Icc 0 T,
      ‖∫ s in 0..t, P.forcePath ν A world s - P.averagedForce Q π ν A‖ ≤
        forcePrefix J := by
  intro t ht
  have hi : IntervalIntegrable (fun s ↦ P.forcePath ν A world s -
      P.averagedForce Q π ν A) volume 0 t :=
    (P.forcePath_integrable ν A world hm ht.1).sub intervalIntegrable_const
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro c
  rw [intervalIntegral_eval hi, Real.norm_eq_abs]
  exact (hp (.inl c) t ht).trans ((le_abs_self _).trans (by
    simpa only [forcePrefix, Real.norm_eq_abs] using
      norm_le_pi_norm (fun c : Slow d ↦ J (.inl c)) c))

end Model
end
end MindFormal.A617Choice.Training.Marked
