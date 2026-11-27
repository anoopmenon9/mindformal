import MindFormal.Tools.DampedVector

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory

/-- Nonnegative loss cannot amplify a later forcing value. -/
theorem stable_kernel_le_one {μ : ℝ → ℝ} {t s : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hμ0 : ∀ u∈Icc 0 t,0 ≤ μ u)
    (hs : s∈Icc (0 : ℝ) t) : doseKernel μ t s ≤ 1 := by
  have hleft : IntervalIntegrable μ volume 0 s := hμ.mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hs.2)
  have hright : IntervalIntegrable μ volume s t := hμ.mono_set (by
    rw [uIcc_of_le hs.2,uIcc_of_le ht]
    exact Icc_subset_Icc hs.1 le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hn : 0 ≤ ∫ u in s..t,μ u := intervalIntegral.integral_nonneg hs.2
    (fun u hu ↦ hμ0 u ⟨hs.1.trans hu.1,hu.2⟩)
  rw [doseKernel,Real.exp_le_one_iff]
  linarith

/-- The stable forcing bill is bounded by the complete undamped absolute
forcing occupation, even when the loss depends on the whole native path. -/
theorem stable_forcing_bill {μ F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hμ0 : ∀ u∈Icc 0 t,0 ≤ μ u)
    (hF : IntervalIntegrable F volume 0 t) :
    forcingBill μ F t ≤ ∫ s in (0 : ℝ)..t,|F s| := by
  apply intervalIntegral.integral_mono_on ht
    (hF.norm.continuousOn_mul (doseKernel_continuousOn hμ)) hF.norm
  intro s hs
  exact mul_le_of_le_one_left (abs_nonneg _) (stable_kernel_le_one ht hμ hμ0 hs)

/-- Scalar stable variation retains the original cumulative innovation.
The initial coefficient is damped rather than charged as a new forcing. -/
theorem stable_scalar_bound {μ F ξ : ℝ → ℝ} {u u0 t b : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hμ0 : ∀ s∈Icc 0 t,0 ≤ μ s)
    (hF : IntervalIntegrable F volume 0 t) (hξ : ContinuousOn ξ (Icc 0 t))
    (hb : ∀ s∈Icc 0 t,|ξ s| ≤ b)
    (heq : u=doseRetention μ t*u0+(∫ s in (0 : ℝ)..t,doseKernel μ t s*F s)+
      (ξ t-∫ s in (0 : ℝ)..t,doseKernel μ t s*μ s*ξ s)) :
    |u| ≤ |u0|+(∫ s in (0 : ℝ)..t,|F s|)+2*b := by
  have h := damped_vector_bound (V:=ℝ) ht hμ hμ0 hξ
    (by simpa only [Real.norm_eq_abs] using hb)
    (by simpa only [smul_eq_mul,mul_assoc] using heq)
  simp only [Real.norm_eq_abs] at h
  have hr := mul_le_mul_of_nonneg_right (doseRetention_le_one ht hμ0) (abs_nonneg u0)
  have hbill := stable_forcing_bill ht hμ hμ0 hF
  linarith

/-- The complete movement bill contains the initial coefficient's own
loss. No damping term of the full writer is silently discarded. -/
theorem stable_scalar_movement {μ F ξ : ℝ → ℝ} {u u0 t b : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hμ0 : ∀ s∈Icc 0 t,0 ≤ μ s)
    (hF : IntervalIntegrable F volume 0 t) (hξ : ContinuousOn ξ (Icc 0 t))
    (hb : ∀ s∈Icc 0 t,|ξ s| ≤ b)
    (heq : u=doseRetention μ t*u0+(∫ s in (0 : ℝ)..t,doseKernel μ t s*F s)+
      (ξ t-∫ s in (0 : ℝ)..t,doseKernel μ t s*μ s*ξ s)) :
    |u-u0| ≤ (∫ s in (0 : ℝ)..t,|F s-μ s*u0|)+2*b := by
  have hKF := hF.continuousOn_mul (doseKernel_continuousOn hμ)
  have hKμ := (doseKernel_loss_integrable hμ).mul_const u0
  have hI : (∫ s in (0 : ℝ)..t,doseKernel μ t s*(F s-μ s*u0))=
      (∫ s in (0 : ℝ)..t,doseKernel μ t s*F s)-(1-doseRetention μ t)*u0 := by
    simp_rw [mul_sub,← mul_assoc]
    rw [intervalIntegral.integral_sub hKF hKμ,
      intervalIntegral.integral_mul_const,doseKernel_loss_mass hμ]
  have h := stable_scalar_bound ht hμ hμ0 (hF.sub (hμ.mul_const u0)) hξ hb
    (u:=u-u0) (u0:=0) (by rw [mul_zero,zero_add,hI,heq]; ring)
  simpa only [abs_zero,zero_add] using h

end
end MindFormal.A695LogicPaper
