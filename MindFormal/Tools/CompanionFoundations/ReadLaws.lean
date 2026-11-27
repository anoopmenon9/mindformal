import MindFormal.Tools.BinaryInformation
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory Set

theorem equal_law_half {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] (h : P = Q) {D : Set Y} (hD : MeasurableSet D) :
    Page.binaryRisk P Q D = 1/2 := by
  rw [← h]
  have hh := probReal_add_probReal_compl (μ := P) hD
  dsimp only [Page.binaryRisk]
  linarith

/-- S5 for the specified read: the optimum is attained by a measurable
decision. It is a statistical statement, not a native decoder assertion. -/
theorem read_risk {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Page.binaryRisk P Q (Page.densityDecision P Q) = (1 - Page.totalVariation P Q)/2 ∧
      ∀ D : Set Y, MeasurableSet D →
        (1 - Page.totalVariation P Q)/2 ≤ Page.binaryRisk P Q D :=
  Page.binary_optimum P Q

end
end MindFormal.CompanionFoundations
