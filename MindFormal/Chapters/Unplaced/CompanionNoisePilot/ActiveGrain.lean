import MindFormal.Example.CompanionNoisePilot.ActiveGrain
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open MeasureTheory

/-- 07.11.1. Every declared active fine/coarse pair with equal value rates,
constant gains 1 and 1/2, the common projected instrument and strict-past
causal compensation has this whole-run full I--III/D4 conjugacy. Four
original independent sources have positive activity and separate value
amplitudes. The synchronized family, inverse map, minimal normal pushes
and native records are derived, including the zero activity boundary. -/
@[clause "07.11" 1]
theorem result_07_11_1 {Ω : Type*} [MeasurableSpace Ω]
    (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure F.μ] {γ : ℝ} {ε : Fin 2 → ℝ}
    (P : GrainProtocol F C γ ε) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun ∧
    ∀ᵐ ω ∂F.μ,
      (∀ t, (F.globalData ω).driver t = F.driver.path t ω) ∧
      (∀ t, (C.globalData ω).driver t = C.driver.path t ω) ∧
      GrainRunCertificate (F.globalData ω) (C.globalData ω) := active_grain_native F C P

/-- 07.11.2. For the same full native active family, every optional timed
focus/action event, release and termination agrees after the fine label is
projected to its coarse group, on every closed horizon. Histories, equality
of the endogenous paths and the feedback closure are conclusions of the
joint certificate. Original signed relation/value innovations stay live. -/
@[clause "07.11" 2]
theorem result_07_11_2 {Ω : Type*} [MeasurableSpace Ω]
    (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure F.μ] {γ : ℝ} {ε : Fin 2 → ℝ}
    (P : GrainProtocol F C γ ε) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun ∧
    ∀ᵐ ω ∂F.μ,
      (∀ t, (F.globalData ω).driver t = F.driver.path t ω) ∧
      (∀ t, (C.globalData ω).driver t = C.driver.path t ω) ∧
      GrainRunCertificate (F.globalData ω) (C.globalData ω) := active_grain_native F C P

end
end MindFormal.CompanionNoisePilot
