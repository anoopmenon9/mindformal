import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Conditional independence of two event indicators has this moment
factorization. Taking total expectations gives the covariance of their
conditional success probabilities on an arbitrary common history. -/
theorem conditional_event_covariance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (s t : Set Ω) (hs : MeasurableSet[mΩ] s) (ht : MeasurableSet[mΩ] t)
    (independent : μ[(s ∩ t).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω *
        μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    μ.real (s ∩ t) - μ.real s * μ.real t =
      ∫ ω, (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real s) *
        (μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real t) ∂μ := by
  let p := μ[s.indicator (fun _ ↦ (1 : ℝ)) | m]
  let q := μ[t.indicator (fun _ ↦ (1 : ℝ)) | m]
  have ip : Integrable p μ := integrable_condExp
  have iq : Integrable q μ := integrable_condExp
  have ipq : Integrable (fun ω ↦ p ω * q ω) μ := integrable_condExp.congr independent
  have hp : (∫ ω, p ω ∂μ) = μ.real s := by
    rw [integral_condExp hm]
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := μ) (1 : ℝ) hs
  have hq : (∫ ω, q ω ∂μ) = μ.real t := by
    rw [integral_condExp hm]
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := μ) (1 : ℝ) ht
  have hpq : (∫ ω, p ω * q ω ∂μ) = μ.real (s ∩ t) := by
    rw [← integral_congr_ae independent, integral_condExp hm]
    simpa only [smul_eq_mul, mul_one] using
      integral_indicator_const (μ := μ) (1 : ℝ) (hs.inter ht)
  have hid (ω : Ω) : (p ω - μ.real s) * (q ω - μ.real t) =
      p ω * q ω - μ.real s * q ω - μ.real t * p ω + μ.real s * μ.real t := by ring
  change _ = ∫ ω, (p ω - μ.real s) * (q ω - μ.real t) ∂μ
  simp_rw [hid]
  rw [integral_add (f := fun ω ↦ p ω * q ω - μ.real s * q ω - μ.real t * p ω)
    (g := fun _ : Ω ↦ μ.real s * μ.real t)
    ((ipq.sub (iq.const_mul _)).sub (ip.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω ↦ p ω * q ω - μ.real s * q ω)
      (g := fun ω ↦ μ.real t * p ω) (ipq.sub (iq.const_mul _)) (ip.const_mul _),
    integral_sub (f := fun ω ↦ p ω * q ω) (g := fun ω ↦ μ.real s * q ω)
      ipq (iq.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hp, hq, hpq]
  ring

end
end MindFormal.A640Standards
