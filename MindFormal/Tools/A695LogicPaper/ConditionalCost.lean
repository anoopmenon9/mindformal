import MindFormal.Tools.A695LogicPaper.ConditionalPayment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- The instrument's actual conditional processing certificate remains
explicit. It includes execution, fees, acquisition and subsequent baseline
costs whenever the declared payment instrument includes them. -/
theorem conditional_net_payment (info : MeasurableSpace Ω)
    (actual loss : Ω → ℝ) (ha : Integrable actual μ) (hl : Integrable loss μ)
    (threshold cost : ℝ)
    (hpay : (fun _ ↦ threshold)≤ᵐ[μ] μ[actual|info])
    (hcost : μ[loss|info]≤ᵐ[μ] (fun _ ↦ cost)) :
    (fun _ ↦ threshold-cost)≤ᵐ[μ] μ[(fun ω ↦ actual ω-loss ω)|info] := by
  filter_upwards [hpay,hcost,condExp_sub ha hl info] with ω hp hc he
  change threshold-cost≤μ[actual-loss|info] ω
  rw [he]
  change threshold-cost≤μ[actual|info] ω-μ[loss|info] ω
  linarith

/-- A proved bound on the actual nonnegative processing magnitude is a
sufficient conditional cost certificate on every smaller information field. -/
theorem conditional_processing_cap (info : MeasurableSpace Ω) (hinfo : info≤(mΩ))
    (loss : Ω → ℝ) (hl : Integrable loss μ) (cost : ℝ)
    (hcost : loss≤ᵐ[μ] (fun _ ↦ cost)) :
    μ[loss|info]≤ᵐ[μ] (fun _ ↦ cost) := by
  have h := condExp_mono hl (integrable_const cost) hcost (m := info)
  simpa only [condExp_const hinfo cost] using h

end
end MindFormal.A695LogicPaper.SecurityProgram
