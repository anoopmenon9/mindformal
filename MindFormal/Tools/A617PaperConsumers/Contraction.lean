import MindFormal.Tools.A617PaperConsumers.Duration

set_option linter.style.header false

/-! Scalar contraction with an original continuous innovation, without a reset. -/
namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory

theorem proportional_forcing_band {μ F : ℝ → ℝ} {t lo hi : ℝ}
    (ht : 0 ≤ t) (hμ : IntervalIntegrable μ volume 0 t)
    (hF : IntervalIntegrable F volume 0 t)
    (hlo : ∀ s ∈ Icc 0 t, μ s * lo ≤ F s)
    (hhi : ∀ s ∈ Icc 0 t, F s ≤ μ s * hi) :
    lo * (1 - doseRetention μ t) ≤
      (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) ∧
    (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) ≤
      hi * (1 - doseRetention μ t) := by
  have hlow := (doseKernel_loss_integrable hμ).mul_const lo
  have hhigh := (doseKernel_loss_integrable hμ).mul_const hi
  have hmid := hF.continuousOn_mul (doseKernel_continuousOn hμ)
  constructor
  · have h := intervalIntegral.integral_mono_on ht hlow hmid (fun s hs ↦ by
      have hh := mul_le_mul_of_nonneg_left (hlo s hs) (doseKernel_pos μ t s).le
      simpa only [mul_assoc] using hh)
    rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ] at h
    simpa only [mul_comm] using h
  · have h := intervalIntegral.integral_mono_on ht hmid hhigh (fun s hs ↦ by
      have hh := mul_le_mul_of_nonneg_left (hhi s hs) (doseKernel_pos μ t s).le
      simpa only [mul_assoc] using hh)
    rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ] at h
    simpa only [mul_comm] using h

/-- No differentiability of the innovation is required. The two writer
forcing bounds may include the full changing state and prediction. -/
theorem scalar_contraction_band {μ F ξ : ℝ → ℝ} {t lo hi w₀ w b : ℝ}
    (ht : 0 ≤ t) (hμ : IntervalIntegrable μ volume 0 t)
    (hF : IntervalIntegrable F volume 0 t)
    (hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s) (hξ : Continuous ξ)
    (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b)
    (hlo : ∀ s ∈ Icc 0 t, μ s * lo ≤ F s)
    (hhi : ∀ s ∈ Icc 0 t, F s ≤ μ s * hi)
    (he : w = doseRetention μ t * w₀ +
      (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) +
      (ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s)) :
    lo + (w₀ - lo) * doseRetention μ t - 2 * b ≤ w ∧
      w ≤ hi + (w₀ - hi) * doseRetention μ t + 2 * b := by
  have hf := proportional_forcing_band ht hμ hF hlo hhi
  have hn := nonnegative_loss_noise ht hμ hμ0 hξ hb
  constructor <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]

theorem retention_le_exp {μ : ℝ → ℝ} {t c : ℝ}
    (ht : 0 ≤ t) (hμ : IntervalIntegrable μ volume 0 t)
    (hc : ∀ s ∈ Icc 0 t, c ≤ μ s) :
    doseRetention μ t ≤ Real.exp (-c * t) := by
  have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const hμ hc
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact Real.exp_le_exp.mpr (by linarith)

end
end MindFormal.A617PaperConsumers
