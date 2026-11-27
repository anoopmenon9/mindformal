import MindFormal.Chapters.Ch17.EquilibriumTests
import MindFormal.Tools.QuantalIdentification
set_option linter.style.header false

namespace MindFormal.Games
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {A C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]

/-- 19.15 §3: for the declared positive Gaussian response, equality of
learned and game responses is exactly calibration of every payoff contrast.
The learned-response representation is the entry's comparison hold; Gaussian
identification itself is proved, not supplied as `responseIdentifies`.
This does not infer payoff fit or product play from native settling. -/
theorem gaussian_quantal_calibration (variance : A → C → ℝ≥0)
    (positive : ∀ i a, 0 < variance i a) (p learned payoff : A → C → ℝ)
    (learnedResponse : ∀ i, p i =
      Quantal.response (Measure.pi (fun a ↦ gaussianReal 0 (variance i a))) (learned i)) :
    (∀ i, p i = Quantal.response
      (Measure.pi (fun a ↦ gaussianReal 0 (variance i a))) (payoff i)) ↔
        ∀ i a b, learned i a - learned i b = payoff i a - payoff i b := by
  exact quantal_response_calibration
    (fun i ↦ Quantal.response (Measure.pi (fun a ↦ gaussianReal 0 (variance i a))))
    p learned payoff learnedResponse
    (fun i ↦ Quantal.gaussian_response_identifies (variance i) (positive i))

end
end MindFormal.Games
