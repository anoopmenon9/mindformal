import MindFormal.Run.CompanionNoisePilot.PoolCertificate
import MindFormal.Run.CompanionNoisePilot.PoolNoise
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Every fixed gain a≥9 in the printed two-content native protocol
has the joint finite reselection, exclusion, action and positive-support
certificate with the complete ten-original-source failure bill. -/
theorem two_content_native_pool {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 10)) [IsProbabilityMeasure D.μ]
    {a : ℝ} {ε : Fin 10 → ℝ} (P : PoolProtocol D a ε) :
    D.EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 20 * Real.exp (-50) ≤ D.μ.real E ∧
      ∀ ω ∈ E, (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        PoolCertificate (D.globalData ω) a := by
  have hm : MeasurableSet {ω | D.Good ω} :=
    (D.filtration.le 0) _ (physicalBrownian_good_measurable D)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε 1 (1 / 1000)) {ω | D.Good ω} hm
    (physicalBrownian_good_ae D) _
    (two_content_tube_bill D.noise.brownian P.sources.brownian ε P.ε_pos P.ε_le)
  refine ⟨P.complete_run, E, hE, hp, ?_⟩
  intro ω hω
  have hg : D.Good ω := (hs hω).2
  refine ⟨?_, native_pool_certificate (P.path_setup ω) (P.driver_tube ω (hs hω).1)⟩
  intro t
  simp [PhysicalNoiseData.globalData, hg]

end
end MindFormal.CompanionNoisePilot
