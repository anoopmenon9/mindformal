import MindFormal.Tools.ExponentialDose
import MindFormal.Tools.CompanionNoisePilot.Reference
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

/-- The half-open pulse ends at one. Changing its endpoint for a
Lebesgue integral does not prescribe or change its native event. -/
theorem pulse_integral (f : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..2, (Iio (1 : ℝ)).indicator f s) = ∫ s in (0 : ℝ)..1, f s := by
  have hn : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by rw [ae_iff]; simp
  calc
    _ = ∫ s in (0 : ℝ)..2, (Iic (1 : ℝ)).indicator f s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hn] with s hs _
      by_cases h : s ≤ 1
      · have hl : s < 1 := lt_of_le_of_ne h hs
        simp [h, hl]
      · have hl : ¬ s < 1 := fun hh ↦ h hh.le
        simp [h, hl]
    _ = _ := intervalIntegral.integral_indicator (by norm_num)

theorem kernel_lower_two {μ : ℝ → ℝ} (hμ : Continuous μ) {M s : ℝ}
    (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 2) (hb : ∀ u ∈ Icc (0 : ℝ) 2, μ u ≤ M) :
    Real.exp (-2 * M) ≤ doseKernel μ 2 s := by
  have hi : (∫ u in s..2, μ u) ≤ 2 * M := by
    have h1 : (∫ u in s..2, μ u) ≤ (2 - s) * M := by
      calc
        _ ≤ ∫ _u in s..2, M := intervalIntegral.integral_mono_on hs.2
          (hμ.intervalIntegrable s 2) intervalIntegrable_const
          (fun u hu ↦ hb u ⟨hs.1.trans hu.1, hu.2⟩)
        _ = _ := by simp
    nlinarith [mul_nonneg hs.1 hM]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hμ.intervalIntegrable 0 s) (hμ.intervalIntegrable s 2)
  apply Real.exp_le_exp.mpr
  linarith

def oneMarkFloor (a m : ℝ) : ℝ :=
  m * a / 2 * (6 / (5 * Real.exp 1) - 1 / 500) *
    Real.exp (-2 * m * (301 / 500) * (801 / 1000))

theorem oneMarkFloor_pos {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : 0 < oneMarkFloor a m := by
  have heP := Real.exp_pos 1
  have heU : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hf : 0 < 6 / (5 * Real.exp 1) - 1 / 500 := by
    have hh : (1 / 500 : ℝ) < 6 / (5 * Real.exp 1) :=
      (lt_div_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  unfold oneMarkFloor
  positivity

end
end MindFormal.CompanionNoisePilot
