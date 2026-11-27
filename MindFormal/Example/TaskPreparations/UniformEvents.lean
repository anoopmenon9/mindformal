import MindFormal.Example.TaskPreparations.FullNoise
import Mathlib.Probability.Distributions.Uniform
set_option linter.style.header false

/-! Received uncertainty is combined with the native good event by ordinary
measure inequalities. No independence of that event and the response is assumed. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

theorem uniform_interval_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {a b : ℝ} (hu : pdf.IsUniform Z (Icc a b) P) :
    ∀ᵐ ω ∂P, Z ω ∈ Icc a b := by
  rw [ae_iff]
  change P (Z ⁻¹' (Icc a b)ᶜ) = 0
  have hh := hu.measure_preimage (A := (Icc a b)ᶜ) measurableSet_Icc.compl
  simpa only [inter_compl_self, measure_empty, ENNReal.zero_div] using hh

theorem mass_from_good_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {good answer : Set Ω} {caseOK : Ω → Prop} {Q : ℝ}
    (hp : 1 - Q ≤ P.real good) (hc : ∀ᵐ ω ∂P, caseOK ω)
    (hresult : ∀ ω ∈ good, caseOK ω → ω ∈ answer) : 1 - Q ≤ P.real answer := by
  have he : good ∩ {ω | caseOK ω} =ᵐ[P] good := by
    filter_upwards [hc] with ω hω
    simp [hω]
  have hm := measureReal_congr he
  have hs : good ∩ {ω | caseOK ω} ⊆ answer := fun ω hω ↦ hresult ω hω.1 hω.2
  have hl := measureReal_mono (μ := P) hs
  rw [hm] at hl
  exact hp.trans hl

end
end MindFormal.TaskPreparations
