import MindFormal.Example.CompanionTransactions.FocusPersistence
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open MeasureTheory

/-- 18.5.4. In the complete admitted positive-loading native family,
focus starts at awareness 100 and the issued unit pulse remains active
at time 1/2 on a positive-probability set where activity is below 100.
The witness uses an original Brownian tube, with every writer live. -/
@[clause "18.5" 4]
theorem result_18_5_4 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω A641Awareness.ParameterFamily.Coord)
    (hG : CompletedEquationGround G) :
    0 < G.μ {ω | mindActivity ((FocusPersistence.run G hG ω).state (1/2)) 0 < 100 ∧
      (FocusPersistence.run G hG ω).pulse (1/2) 0 = 1} :=
  FocusPersistence.unaware_positive G hG

end
end MindFormal.CompanionTransactions
