import MindTag
import MindFormal.Tools.A695GamesRoles.ScalarCorner

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : A630EncounterLaws.ScalarReference} {gap initial : ℝ}

omit [IsProbabilityMeasure μ] in
/-- 19.18.3, IG1.4's acquisition rate, L697. Only the named scalar
averaged III comparison: constant gain, quiet focus, fixed filters and
uniform own-action exposure, positive scalar read, omitted query writes,
independent private retained innovations and fixed-dispersion preparation.
The primitive rates determine both the target scale and retention. The
finite Gaussian laws, held sign-query probabilities, exact geometric
residual, limit and signed monotonicity are derived. This is no assertion
about the mean, rate, menu or zero limit of an unrestricted native group. -/
@[clause "19.18" 3]
theorem result_19_18_3_L697 (D : ScalarComparison (μ := μ) P gap initial) :
    D.RateLaw := D.rate_law

omit [IsProbabilityMeasure μ] in
/-- 19.20.3, IG3.3, L697. The equal-filter two-outcome continuation
corner uses the actual received low/stop/high returns. Its payoff
difference gives the opponent-passing threshold, and the positive III
read scale gives a limiting passing probability above one half. The
encountered partner probability is supplied, with no assertion that an
arbitrary native population or terminal node supplies these branches. -/
@[clause "19.20" 3]
theorem result_19_20_3_L697 (D : ScalarComparison (μ := μ) P gap initial)
    (low stop high θ : ℝ) (order : low < stop ∧ stop < high)
    (received : gap = continuationGap low stop high θ) :
    (0 < gap ↔ (stop-low)/(high-low) < θ) ∧
    (0 < gap → 1/2 < D.limitProbability) := D.continuation low stop high θ order received

omit [IsProbabilityMeasure μ] in
/-- 19.20.4, L697. The same named IG3.3 corner has the complete
finite Gaussian passing law, explicit acquisition and response error
rates, limit, and increase when the entering mean lies below its target.
Unequal kind rates, unequal delivery filters, live gain, focus and query
writes require the general native certificate rather than this formula. -/
@[clause "19.20" 4]
theorem result_19_20_4_L697 (D : ScalarComparison (μ := μ) P gap initial) :
    D.RateLaw := D.rate_law

end
end MindFormal.A695GamesRoles
