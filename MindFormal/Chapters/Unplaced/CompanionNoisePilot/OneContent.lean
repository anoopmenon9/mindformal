import MindFormal.Example.CompanionNoisePilot.OneContentMark
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

/-- 04.14.1. Every admitted primitive instance of the printed full-D
one-content protocol has its synchronously coupled quiet partner. Both
complete native runs have the original innovations on a measurable event
of probability at least 1-8 exp(-25). The actual focus/action searches,
half-open pulse and strictly positive H=2 relation mark obey the exact
identity and lower bound (17); II, III and both races remain live. -/
@[clause "04.14" 1]
theorem result_04_14_1 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) [IsProbabilityMeasure D.μ]
    {a m γ : ℝ} {ε : Fin 4 → ℝ} (P : OneProtocol D a m γ ε 0) :
    D.EvaluatedCompleteRun ∧ (quietData D).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 8 * Real.exp (-25) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t, ((quietData D).globalData ω).driver t = D.driver.path t ω) ∧
        OnePairCertificate (D.globalData ω) ((quietData D).globalData ω) a m :=
  one_content_native_mark D P

/-- 04.14.2. On that same measurable success event, the complete paired
native activity and D4 trace paths agree exactly throughout [0,2],
despite the strictly positive relation difference and quantitative (17).
The equality and mark are joint fields of OnePairCertificate, not supplied
coupling or successful-episode premises. -/
@[clause "04.14" 2]
theorem result_04_14_2 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) [IsProbabilityMeasure D.μ]
    {a m γ : ℝ} {ε : Fin 4 → ℝ} (P : OneProtocol D a m γ ε 0) :
    D.EvaluatedCompleteRun ∧ (quietData D).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 8 * Real.exp (-25) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t, ((quietData D).globalData ω).driver t = D.driver.path t ω) ∧
        OnePairCertificate (D.globalData ω) ((quietData D).globalData ω) a m :=
  one_content_native_mark D P

end
end MindFormal.CompanionNoisePilot
