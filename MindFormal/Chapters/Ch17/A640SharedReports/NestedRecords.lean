import MindTag
import MindFormal.Tools.A640SharedReports.NestedRecords

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open MeasureTheory A641Practice

/-- KM1.11. P: actual old and enlarged retained report sigma fields for
the same calibrated private sign. H: square integrability and genuine
record inclusion, with the other kind's posterior variance retained.
Steps: none. C: the A posterior-variance drop is the actual nonnegative
squared projection distance and gives exactly the printed A marginal.
The independent fixed-channel comparison identifies these information
risks with its v_k; native acquired errors are not made independent. -/
@[clause "19.28" 32]
theorem result_19_28_32_nested_L642 {Ω:Type*} {old new:MeasurableSpace Ω} [m₀:MeasurableSpace Ω]
    {μ:Measure Ω} (ho:old ≤ m₀) (hn:new ≤ m₀) (enlarged:old ≤ new)
    (Y:Ω→₂[μ] ℝ) (a b c w:ℝ) :
    let d:=informationRisk ho Y-informationRisk hn Y
    d=‖recordPosterior hn Y-recordPosterior ho Y‖^2 ∧ 0 ≤ d ∧
      missingRisk a b c (informationRisk ho Y) w-
        missingRisk a b c (informationRisk hn Y) w=d*(a^2+c^2*(1-w)) := by
  obtain ⟨he,hnn⟩:=nested_information_drop ho hn enlarged Y
  refine ⟨he,hnn,?_⟩
  unfold missingRisk
  ring

/-- KM1.11. P/H: the actual B record refinement and complete other-kind
variance. Steps: none. C: the exact B marginal and its proved nonnegative
posterior-variance drop; this does not guarantee a positive net task gain. -/
@[clause "19.28" 33]
theorem result_19_28_33_nested_L642 {Ω:Type*} {old new:MeasurableSpace Ω} [m₀:MeasurableSpace Ω]
    {μ:Measure Ω} (ho:old ≤ m₀) (hn:new ≤ m₀) (enlarged:old ≤ new)
    (Y:Ω→₂[μ] ℝ) (a b c v:ℝ) :
    let d:=informationRisk ho Y-informationRisk hn Y
    d=‖recordPosterior hn Y-recordPosterior ho Y‖^2 ∧ 0 ≤ d ∧
      missingRisk a b c v (informationRisk ho Y)-
        missingRisk a b c v (informationRisk hn Y)=d*(b^2+c^2*(1-v)) := by
  obtain ⟨he,hnn⟩:=nested_information_drop ho hn enlarged Y
  refine ⟨he,hnn,?_⟩
  unfold missingRisk
  ring

end
end MindFormal.A640SharedReports
