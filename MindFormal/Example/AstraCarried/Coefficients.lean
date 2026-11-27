import MindFormal.Example.AstraCarried.Primitives

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- The inherited scalar-value CT1 drift is exactly this native family's
drift. Changing its native attention read to Y = 0 does not change I–III/D4. -/
abbrev coefficients (N : ℕ) (P : Parameters) (e : ℝ) :=
  CoholdingExample.coefficients N P.toParameters e

theorem coefficients_eq (N : ℕ) (P : Parameters) (e : ℝ) :
    canonicalPresenceData (mind N 1 (by omega) P e).drift = coefficients N P e := by
  rfl

theorem coefficients_nu (N : ℕ) (P : Parameters) (e : ℝ) :
    (coefficients N P e).activity.ν = (P.ν : ℝ) := rfl

theorem coefficients_sigma (N : ℕ) (P : Parameters) (e : ℝ) :
    (coefficients N P e).activity.σ = (17 / 1000 : ℝ) := by norm_num [coefficients,
  CoholdingExample.coefficients, canonicalPresenceData, CoholdingExample.mind,
  RationalMind.toInstance, EquationInstance.drift, CoholdingExample.rationalData]

theorem coefficients_g (N : ℕ) (P : Parameters) (e : ℝ) :
    (coefficients N P e).activity.g = (1 / 10 : ℝ) := by norm_num [coefficients,
  CoholdingExample.coefficients, canonicalPresenceData, CoholdingExample.mind,
  RationalMind.toInstance, EquationInstance.drift, CoholdingExample.rationalData]

theorem coefficientRegular (N : ℕ) (P : Parameters) :
    PhysicalCoefficientRegularity (coefficients N P 1) :=
  canonicalPresence_regular_of_primitives (mind N 1 (by omega) P 1).drift
    (admission N 1 (by omega) P (show (0 : ℝ) < 1 by norm_num)).regular
    (admission N 1 (by omega) P
      (show (0 : ℝ) < 1 by norm_num)).presence_derivative_lipschitz

end
end MindFormal.AstraCarried
