import MindFormal.Example.CompanionNoisePilot.TwoContentPool
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

/-- 04.15.1. Every fixed a≥9 in the printed full-D, ten-source
two-content subclass has actual source reselection at every focus release
k/4≤1 and associate activity at most .002, with probability at least
1-20 exp(-50). The joint certificate includes the moving II/III/D4
coordinates, the distinct native action calendar and original sources. -/
@[clause "04.15" 1]
theorem result_04_15_1 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 10)) [IsProbabilityMeasure D.μ]
    {a : ℝ} {ε : Fin 10 → ℝ} (P : PoolProtocol D a ε) :
    D.EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 20 * Real.exp (-50) ≤ D.μ.real E ∧
      ∀ ω ∈ E, (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        PoolCertificate (D.globalData ω) a :=
  two_content_native_pool D P

/-- 04.15.2. On that same native finite certificate the incoming
relation stays above .998 and its actual transformed input lies in
(.718,.904). Its unopposed normalized target exceeds .31>.05 while
the complete pool gives target zero and activity below awareness.
The diagnostic and the finite probability share the entire native run. -/
@[clause "04.15" 2]
theorem result_04_15_2 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 10)) [IsProbabilityMeasure D.μ]
    {a : ℝ} {ε : Fin 10 → ℝ} (P : PoolProtocol D a ε) :
    D.EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 20 * Real.exp (-50) ≤ D.μ.real E ∧
      ∀ ω ∈ E, (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        PoolCertificate (D.globalData ω) a :=
  two_content_native_pool D P

end
end MindFormal.CompanionNoisePilot
