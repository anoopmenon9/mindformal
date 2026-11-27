import MindFormal.Tools.A641Practice.RecordRisk
import MindFormal.Tools.A640SharedReports.Composition
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open MeasureTheory A641Practice

/-- The actual posterior-variance reduction of an enlarged retained
record is a squared projection distance. It is nonnegative even when the
new report adds no distinction. This is not an assumption about a desired
execution map or native independence. -/
theorem nested_information_drop {Ω:Type*} {old new:MeasurableSpace Ω} [m₀:MeasurableSpace Ω]
    {μ:Measure Ω} (ho:old ≤ m₀) (hn:new ≤ m₀) (enlarged:old ≤ new)
    (Y:Ω→₂[μ] ℝ) :
    informationRisk ho Y-informationRisk hn Y=
      ‖recordPosterior hn Y-recordPosterior ho Y‖^2 ∧
    0 ≤ informationRisk ho Y-informationRisk hn Y := by
  have hr:AEStronglyMeasurable[new] (recordPosterior ho Y) μ:=
    AEStronglyMeasurable.mono enlarged (aestronglyMeasurable_condExpL2 ho Y)
  have hh:=record_risk_decomposition hn Y (recordPosterior ho Y) hr
  change informationRisk ho Y=informationRisk hn Y+
    ‖recordPosterior hn Y-recordPosterior ho Y‖^2 at hh
  constructor
  · linarith
  · linarith [sq_nonneg ‖recordPosterior hn Y-recordPosterior ho Y‖]

end
end MindFormal.A640SharedReports
