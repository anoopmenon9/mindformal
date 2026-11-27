import MindFormal.Tools.ExponentialDose

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory

theorem exponential_noise_parts (μ ξ : ℝ → ℝ) (t : ℝ) :
    Real.exp (-∫ s in (0:ℝ)..t, μ s) *
      (Real.exp (∫ s in (0:ℝ)..t, μ s) * ξ t -
        ∫ s in (0:ℝ)..t, ξ s * (μ s * Real.exp (∫ u in (0:ℝ)..s, μ u))) =
      ξ t - ∫ s in (0:ℝ)..t, doseKernel μ t s * μ s * ξ s := by
  have he : Real.exp (-∫ s in (0:ℝ)..t, μ s) *
      Real.exp (∫ s in (0:ℝ)..t, μ s) = 1 := by
    rw [← Real.exp_add]; simp
  rw [mul_sub, ← mul_assoc, he, one_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [doseKernel, Real.exp_add]
  ring

/-- The full moving nonnegative loss gives a noise allowance of 2b.
The kernel is used only in an ordinary pathwise integral. -/
theorem dose_noise_bound {μ ξ : ℝ → ℝ} {t b : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hξ : Continuous ξ)
    (hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s) (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b) :
    |ξ t - ∫ s in (0:ℝ)..t, doseKernel μ t s * μ s * ξ s| ≤ 2*b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl,ht⟩)
  have hi := ((doseKernel_loss_integrable hμ).mul_continuousOn hξ.continuousOn).abs
  have hj := (doseKernel_loss_integrable hμ).mul_const b
  have hm : |∫ s in (0:ℝ)..t, doseKernel μ t s * μ s * ξ s| ≤ b := by
    calc
      _ ≤ ∫ s in (0:ℝ)..t, |doseKernel μ t s * μ s * ξ s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0:ℝ)..t, doseKernel μ t s * μ s * b := by
        apply intervalIntegral.integral_mono_on ht hi hj
        intro s hs
        rw [abs_mul, abs_mul, abs_of_pos (doseKernel_pos _ _ _), abs_of_nonneg (hμ0 s hs)]
        exact mul_le_mul_of_nonneg_left (hb s hs)
          (mul_nonneg (doseKernel_pos _ _ _).le (hμ0 s hs))
      _ = (1-doseRetention μ t)*b := by
        rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ]
      _ ≤ b := by
        have hp : 0 ≤ doseRetention μ t := (Real.exp_pos _).le
        nlinarith
  exact (abs_sub _ _).trans (by linarith [hb t ⟨ht,le_rfl⟩])

theorem center_tests {w c z w0 forcing fraction b need : ℝ}
    (he : w = c+z) (hc : c = fraction*w0+forcing) (hz : |z| ≤ 2*b) :
    (need ≤ c-2*b → need ≤ w) ∧
    (c+2*b < need → w < need) ∧
    ((1-fraction)*w0+2*b < forcing → w0 < w) ∧
    (w0 < w ↔ (1-fraction)*w0 < forcing+z) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  constructor
  · intro h; linarith
  constructor
  · intro h; linarith
  constructor
  · intro h; nlinarith
  · constructor <;> intro h <;> nlinarith

end
end MindFormal.A641Practice
