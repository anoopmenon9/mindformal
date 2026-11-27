import MindFormal.Tools.A695LogicPaper.PaymentCoupling
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Bounds on every permitted information event give the actual
conditional expectation bound, with no pointwise or marginal substitute. -/
theorem conditional_payment_of_integrals (info : MeasurableSpace Ω)
    (hinfo : info ≤ (mΩ))
    (actual : Ω → ℝ) (ha : Integrable actual μ)
    (threshold : ℝ)
    (h : ∀ B : Set Ω,MeasurableSet[info] B →
      threshold*μ.real B≤∫ ω in B,actual ω ∂μ) :
    (fun _ ↦ threshold)≤ᵐ[μ] μ[actual|info] := by
  have hc : StronglyMeasurable[info] (μ[actual|info]) := stronglyMeasurable_condExp
  apply ae_le_of_ae_le_trim (μ := μ) (hm := hinfo)
    (f₁ := fun _ : Ω ↦ threshold) (f₂ := μ[actual|info])
  refine ae_le_of_forall_setIntegral_le (integrable_const threshold)
    (Integrable.trim hinfo integrable_condExp hc) ?_
  intro B hB _
  rw [← setIntegral_trim hinfo stronglyMeasurable_const hB,
    ← setIntegral_trim hinfo hc hB,setIntegral_condExp hinfo ha hB]
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using h B hB

/-- The bounded execution discrepancy is charged conditionally on every
allowed information set before passing to the conditional payment. -/
theorem conditional_priced_payment (info : MeasurableSpace Ω)
    (hinfo : info ≤ (mΩ)) (actual ideal : Ω → ℝ)
    (ha : Integrable actual μ) (hi : Integrable ideal μ)
    (bad : Set Ω) (hm : @MeasurableSet Ω mΩ bad) (R p threshold : ℝ) (hR : 0≤R)
    (hrange : ∀ ω,ideal ω-actual ω≤R)
    (hagree : ∀ ω,ω∉bad → actual ω=ideal ω)
    (hbad : ∀ B : Set Ω,MeasurableSet[info] B →
      μ.real (B ∩ bad)≤p*μ.real B)
    (hsecurity : ∀ B : Set Ω,MeasurableSet[info] B →
      threshold*μ.real B≤∫ ω in B,ideal ω ∂μ) :
    (fun _ ↦ threshold-R*p)≤ᵐ[μ] μ[actual|info] := by
  apply @conditional_payment_of_integrals Ω mΩ μ _ info hinfo actual ha (threshold-R*p)
  intro B hB
  exact @priced_payment_integral Ω mΩ μ _ actual ideal ha hi bad B hm R p threshold hR
    hrange hagree (hbad B hB) (hsecurity B hB)

end
end MindFormal.A695LogicPaper.SecurityProgram
