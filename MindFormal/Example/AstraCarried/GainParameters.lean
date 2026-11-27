import MindFormal.Example.AstraCarried.Coefficients
import MindFormal.Run.AstraCarried.GainComparison

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

def Parameters.withGain (P : Parameters) (m : ℚ) (hm : 0 < m) : Parameters :=
  {P with m := m, m_pos := hm}

/-- A positive primitive gain can be chosen after all fixed-reference
constants. Changing it changes precisely the two-writer coefficient. -/
theorem coefficients_withGain (N : ℕ) (P : Parameters) (m : ℚ) (hm : 0 < m) (e : ℝ) :
    coefficients N (P.withGain m hm) e = gainComparison (coefficients N P 1) m := by
  simp [coefficients, CoholdingExample.coefficients, canonicalPresenceData,
    CoholdingExample.mind, RationalMind.toInstance, EquationInstance.drift,
    CoholdingExample.rationalData, Parameters.withGain, gainComparison]

theorem coefficients_gain_identity (N : ℕ) (P : Parameters) (e : ℝ) :
    coefficients N P e = gainComparison (coefficients N P 1) P.m := by
  simpa only [Parameters.withGain] using coefficients_withGain N P P.m P.m_pos e

end
end MindFormal.AstraCarried
