import MindFormal.Tools.A881RecallReports.Confidence

set_option linter.style.header false

namespace MindFormal.A897RecallCompletion

/-- The confidence coordinate is fixed before reading a report. Only the
margin branch requires a nonempty set of competing accounts. -/
inductive RatingCoordinate (C : Type*) where
  | activity
  | margin (competitors : Finset C) (nonempty : competitors.Nonempty)

def RatingCoordinate.competitors {C : Type*} : RatingCoordinate C → Finset C
  | .activity => ∅
  | .margin Q _ => Q

end MindFormal.A897RecallCompletion
