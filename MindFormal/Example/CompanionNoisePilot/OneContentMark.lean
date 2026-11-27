import MindFormal.Run.CompanionNoisePilot.OneProtocol
import MindFormal.Run.CompanionNoisePilot.OneCertificate
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The entire native one-content paired pilot. Both runs are constructed
from the primitive stochastic data. On a measurable event of probability
at least 1-8 exp(-25), their drivers are the original sources and their
native records, exact path equality and complete-II mark obey the printed
certificate. The quiet partner changes only the initial positive value. -/
theorem one_content_native_mark {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) [IsProbabilityMeasure D.μ]
    {a m γ : ℝ} {ε : Fin 4 → ℝ} (P : OneProtocol D a m γ ε 0) :
    D.EvaluatedCompleteRun ∧ (quietData D).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 8 * Real.exp (-25) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t, ((quietData D).globalData ω).driver t = D.driver.path t ω) ∧
        OnePairCertificate (D.globalData ω) ((quietData D).globalData ω) a m := by
  have hm : MeasurableSet {ω | D.Good ω} :=
    (D.filtration.le 0) _ (physicalBrownian_good_measurable D)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε 2 (1 / 1000)) {ω | D.Good ω} hm
    (physicalBrownian_good_ae D) _
    (one_content_tube_bill D.noise.brownian P.sources.brownian ε P.ε_pos P.ε_le)
  refine ⟨P.complete_run, P.quiet.complete_run, E, hE, hp, ?_⟩
  intro ω hω
  have hg : D.Good ω := (hs hω).2
  have hi (t : ℝ≥0) : (D.globalData ω).driver t = D.driver.path t ω := by
    simp [PhysicalNoiseData.globalData, hg]
  have ht := one_driver_tube D ε P.matrix ω (hs hω).1
  have hqt := quietData_tube D ω ht
  refine ⟨hi, (fun t ↦ (quietData_driver D ω t).trans (hi t)), ?_⟩
  exact one_content_mark_path (P.path_setup ω) (P.quiet.path_setup ω) ht hqt
    (fun t _ ↦ congrFun (quietData_driver D ω t.toNNReal).symm (.inr (.inl 0)))
    (fun t _ ↦ congrFun (quietData_driver D ω t.toNNReal).symm (.inl (0, 0)))
    (P.value_start ω).1 (P.value_start ω).2
    (P.quiet.value_start ω).1 (P.quiet.value_start ω).2

end
end MindFormal.CompanionNoisePilot
