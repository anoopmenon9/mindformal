import MindFormal.Tools.A695LogicPaper.ConditionalCost

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Eventwise implementation calibration transfers a conditional payment
bound. The fault probability is conditional on the same permitted information. -/
theorem conditional_calibrated_payment (info : MeasurableSpace Ω) (hinfo : info≤(mΩ))
    (actual ideal : Ω → ℝ) (ha : Integrable actual μ) (hi : Integrable ideal μ)
    (bad : Set Ω) (hm : @MeasurableSet Ω mΩ bad) (R p threshold : ℝ) (hR : 0≤R)
    (hrange : ∀ ω,ideal ω-actual ω≤R)
    (hagree : ∀ ω,ω∉bad → actual ω=ideal ω)
    (hbad : ∀ B : Set Ω,MeasurableSet[info] B → μ.real (B ∩ bad)≤p*μ.real B)
    (hsecurity : (fun _ ↦ threshold)≤ᵐ[μ] μ[ideal|info]) :
    (fun _ ↦ threshold-R*p)≤ᵐ[μ] μ[actual|info] := by
  apply @conditional_priced_payment Ω mΩ μ _ info hinfo actual ideal ha hi
    bad hm R p threshold hR hrange hagree hbad
  intro B hB
  have h := integral_mono_ae (μ := μ.restrict B) (integrable_const threshold).integrableOn
    integrable_condExp.integrableOn (ae_restrict_of_ae hsecurity)
  rw [setIntegral_const,smul_eq_mul,setIntegral_condExp hinfo hi hB] at h
  simpa only [mul_comm] using h

end
end MindFormal.A695LogicPaper.SecurityProgram
