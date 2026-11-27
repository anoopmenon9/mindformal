import MindFormal.Chapters.Unplaced.CompanionSocial.Selection
import MindFormal.Chapters.Unplaced.CompanionSocial.Stationarity
import MindFormal.Chapters.Unplaced.CompanionSocial.FairBit
import MindFormal.Chapters.Unplaced.CompanionSocial.Deadlines
import MindFormal.Chapters.Unplaced.CompanionSocial.FiniteChannels
import MindFormal.Chapters.Unplaced.CompanionSocial.HiddenMinds
import MindFormal.Chapters.Unplaced.CompanionSocial.DriftingWorld

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory

/-- 19.1.1: the observer identifies precisely the controlled-law quotient
of the admitted mind/world preparations on its explicitly declared
interface and allowed protocol family. No hidden-state equality follows
from belonging to one observed class. -/
@[clause "19.1" 1]
theorem result_19_1_1 {M P R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (x y : M) :
    Quotient.mk (ObservedQuotient.setoid law allowed) x =
        Quotient.mk (ObservedQuotient.setoid law allowed) y ↔
      ∀ p ∈ allowed, law p x = law p y :=
  ObservedQuotient.quotient_exact law allowed x y

end
end MindFormal.CompanionSocial
