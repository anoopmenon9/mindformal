import MindFormal.Tools.A641Practice.RecordRisk
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- AS6.13 for the actual specified complete record and read. Extra
private information must be included in that record. Both terms are
the true L2 risks, and execution loss is nonnegative. -/
@[clause "23.9" 24]
theorem result_23_9_24_L646 {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀)
    (Y read₁ read₂ : Ω →₂[μ] ℝ) (hr₁ : AEStronglyMeasurable[m₁] read₁ μ)
    (hr₂ : AEStronglyMeasurable[m₂] read₂ μ) :
    recordRisk Y read₁=informationRisk h₁ Y+executionRisk h₁ Y read₁ ∧
    recordRisk Y read₂=informationRisk h₂ Y+executionRisk h₂ Y read₂ ∧
    0 ≤ executionRisk h₁ Y read₁ ∧ 0 ≤ executionRisk h₂ Y read₂ ∧
    (recordRisk Y read₂ < recordRisk Y read₁ ↔
      informationRisk h₁ Y-informationRisk h₂ Y > executionRisk h₂ Y read₂-executionRisk h₁ Y read₁) :=
  ⟨record_risk_decomposition h₁ Y read₁ hr₁,record_risk_decomposition h₂ Y read₂ hr₂,
    sq_nonneg _,sq_nonneg _,risk_improves_iff h₁ h₂ Y read₁ read₂ hr₁ hr₂⟩

end
end MindFormal.A641Practice
