import MindFormal.Chapters.Unplaced.CompanionObservation.Probability
import MindFormal.Chapters.Unplaced.CompanionObservation.NativePreparation
import MindFormal.Chapters.Unplaced.CompanionObservation.PairedRelations

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open MeasureTheory

/-- 07.12.3: when the complete marginal experiments' distributions are
unchanged, their total variation is zero for every copy. The observation
type is the declared complete marginal experiment, and unchanged laws are
the printed premise; no selected summary substitutes for that premise. -/
@[clause "07.12" 3]
theorem result_07_12_3 {R K : Type*} [MeasurableSpace R]
    (marginal marginal' : K → Measure R)
    (unchanged : ∀ k, marginal k = marginal' k) :
    ∀ k, recordTV (marginal k) (marginal' k) = 0 := by
  intro k
  rw [← unchanged k]
  exact recordTV_self _

end
end MindFormal.CompanionObservation
