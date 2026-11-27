import MindFormal.Run.A695LogicPaper.TC7OwnNoise
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- One measurable event bounds every original row of the complete own
run. The loading, horizon and allowance price the event; no successful
state, focus or response is supplied. -/
theorem native_own_driver_event {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 6 1 Unit Unit Unit) {σ b : ℝ}
    (hσ : 0<σ) (hσb : 1000*σ ≤ b)
    (hrow : ∀ c z,z∈instanceArgumentDomain →
      ∑ k,(E.mind.amplitude z c k)^2 ≤ σ^2)
    (H : ℝ≥0) (hH : (H : ℝ)∈Ioc (0 : ℝ) 2) :
    ∃ good : Set Ω,MeasurableSet good ∧ (999/1000 : ℝ) ≤ E.ground.μ.real good ∧
      good ⊆ {ω | E.own.data.toPhysicalNoiseData.Good ω} ∧
      ∀ ω∈good,∀ t∈Icc (0 : ℝ) (H : ℝ),∀ c,
        |(E.supportHistory ω).driver t.toNNReal c| ≤ b := by
  let S := (boundedOwnExperiment E hσ hrow).data.toPhysicalNoiseData
  have : IsProbabilityMeasure S.μ := E.ground.probability
  have hgm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good,hm,hs,hp,hn⟩ := noise_excursion_event S.driver H (fun _ ↦ 1000)
    (by intro; norm_num) univ {ω | S.Good ω} MeasurableSet.univ hgm
    (physicalBrownian_good_ae S) (εu:=0) (by simp)
  have hfail : S.driver.failure H (fun _ ↦ 1000) ≤ (1/1000 : ℝ) :=
    own_failure_small hσ hH
  change 1-min 1 (0+S.driver.failure H (fun _ ↦ 1000)) ≤ E.ground.μ.real good at hp
  have hsub : good ⊆ {ω | E.own.data.toPhysicalNoiseData.Good ω} :=
    fun ω hω ↦ (hs hω).2
  refine ⟨good,hm,by linarith [min_le_right (1 : ℝ) (0+S.driver.failure H
    (fun _ ↦ 1000))],hsub,?_⟩
  intro ω hω t ht c
  rw [E.own_driver_eq (hsub hω)]
  have h := hn ω hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) c
  change |E.ownPath t.toNNReal ω c| ≤ σ*1000 at h
  linarith

end
end MindFormal.A695LogicPaper.TC7
