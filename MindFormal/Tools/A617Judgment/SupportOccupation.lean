import MindFormal.Tools.A617Judgment.SupportPolynomials
import MindFormal.Tools.A617Judgment.SupportReference
import MindFormal.Tools.A617Judgment.SupportWeightedOccupation
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.SlowParameters
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [hd : NeZero d] (P : SlowParameters) (reward : Fin 2 → Fin d → ℝ)

omit [NeZero d]

abbrev Atom (d : ℕ) := Slow d ⊕ (Slow d × Slow d)

def polynomial : Atom d → Quadratic (Fin d)
  | .inl c => P.force reward c
  | .inr (c,k) => P.coefficient c k

def correctorBound (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ) (h : Atom d) : ℝ :=
  Quadratic.bound (Quadratic.normalizedSolution Q π ν P.rate A (P.polynomial reward h)) A

def prefixAllowance (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ)
    (z : Atom d → ℝ) (h : Atom d) : ℝ :=
  2*P.correctorBound reward Q π ν A h+z h

def occupationFailure (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A T : ℝ)
    (q : ℝ≥0) (z : Atom d → ℝ) : ℝ :=
  ∑ h,16*(q : ℝ)*(P.correctorBound reward Q π ν A h)^2*T/(z h)^2

def centeredPolynomial (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ)
    (world : ℝ → Fin d) (h : Atom d) (t : ℝ) : ℝ :=
  Quadratic.path (P.polynomial reward h) ν P.rate A world (world t) t-
    Quadratic.average Q π ν P.rate A (P.polynomial reward h)

theorem centeredPolynomial_integrable (Q : Generator (Fin d)) (π : Fin d → ℝ) (ν A : ℝ)
    (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t=i})
    {T : ℝ} (hT : 0 ≤ T) (h : Atom d) :
    IntervalIntegrable (P.centeredPolynomial reward Q π ν A world h) volume 0 T :=
  (Quadratic.switching_path_integrable (P.polynomial reward h) ν P.rate A world hm hT).sub
    intervalIntegrable_const

include hd in
/-- One finite clock event for every complete block coefficient. Zero
coefficients remain in the family and have zero corrector price. -/
theorem occupation_event (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1) {ν A T : ℝ}
    (hν : 0 < ν) (hrate : 0 < P.rate) (hA : 0 ≤ A) (hT : 0 < T)
    (K : ℕ) (hK : T < K) (initial : Fin d)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (z : Atom d → ℝ) (hz : ∀ h, 0 < z h) :
    ∃ E : Set (Clock.Space (Fin d → Fin d)), MeasurableSet E ∧
      1-min 1 (P.occupationFailure reward Q π ν A T q z) ≤
        (Clock.law q (Q.markLaw q hq hcap)).real E ∧
      ∀ ω ∈ E, Clock.Simple ω ∧ ∀ h t, t ∈ Icc 0 T →
        |∫ s in 0..t,P.centeredPolynomial reward Q π ν A (Clock.world ω K initial) h s| ≤
          P.prefixAllowance reward Q π ν A z h := by
  exact Quadratic.finite_occupation_event Q hir π hπ hπ1 (P.polynomial reward)
    hν hrate hA hT K hK initial q hq hcap z hz

end
end MindFormal.A617Judgment.SupportLearning.SlowParameters
