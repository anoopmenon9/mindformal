import MindFormal.Tools.A641Practice.PhaseRoot
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

/-- AS4.8's isolated two-phase mean-write comparison. The common linear
coefficient contains correction and binding. This is not an actual mean
relation or a stationary-distribution constructor. -/
@[clause "23.8" 28]
theorem result_23_8_28_L646 {p M1 M0 L W1 W0 : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hM1 : 0 < M1) (hM0 : 0 < M0) (hL : 0 < L) :
    (∀ W, p*M1*(L*(W1-W))+(1-p)*M0*(L*(W0-W)) = 0 ↔
      W = phaseRoot p M1 M0 W1 W0) ∧
    phaseRoot p M1 M0 W1 W0-(p*W1+(1-p)*W0) =
      p*(1-p)*(M1-M0)*(W1-W0)/(p*M1+(1-p)*M0) ∧
    (∀ high, M1 < high →
      phaseRoot p high M0 W1 W0-phaseRoot p M1 M0 W1 W0 =
        p*(1-p)*M0*(high-M1)*(W1-W0)/
          ((p*high+(1-p)*M0)*(p*M1+(1-p)*M0))) := by
  refine ⟨fun _ ↦ phase_zero_iff hp hp1 hM1 hM0 hL,
    phase_displacement hp hp1 hM1 hM0, ?_⟩
  intro high hh
  exact phase_gain_change hp hp1 (hM1.trans hh) hM1 hM0

end
end MindFormal.A641Practice
