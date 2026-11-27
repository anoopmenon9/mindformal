import MindTag
import MindFormal.Run.A881NativeBudgets.RoundCertificate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 05.20.5, whole conditional round calculation. Unfold
NativeRoundCertificate and RoundCalculation: the complete visit/wait
convolution gives the affine update, multiplier, stationary minimum,
monotone convergence, all initial waits, continuous maintenance, exact
largest-integer logarithmic maximum and min(N,K) calculation cap. Feasible
native selection is paid by actual IV events or the original awareness,
qualification and strict all-content score inequalities. Finite visit sums
are evaluated at the actual test time and transferred to actual activities
and the same usable-count test by the sharp entering/target/original-noise
brackets. Targets are the complete native targets with both writers, traces,
both clocks and the causal world live. Actual conclusions concern finite
horizons; attaining the capped calculation requires the stated feasible
maximal selection. The full-pool field derives the required positive
numerator and b<1-g; the noise field prices all original coordinate rows
and the preparation exclusion without an independence assumption. Its
global row enclosure is a premise, and a local box still requires the
printed separate first-exit closure. -/
@[clause "05.20" 5]
theorem result_05_20_5_L883
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    NativeRoundCertificate E := native_round_certificate E

end
end MindFormal.A881NativeBudgets
