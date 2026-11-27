import MindFormal.Chapters.Ch08.A695LearningValue.DirectNumbers
import MindFormal.Example.A695LearningValue.ValueWorld

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory ValueDelay

/-- The bounded pulse's integrating-factor integral is exactly the
finite-width delay curve, with the postdelivery multiplier retained. -/
theorem fading_pulse (chi d : ℝ) (hd : 0 ≤ d) (hend : d + 1 / 4 ≤ 1) :
    fadingScalar 1 chi (pulse d) 1 = Real.exp (chi * Real.exp (-2)) *
      ∫ s in d..d + 1 / 4, delayKernel 1 chi s := by
  unfold fadingScalar
  simp only [mul_one, neg_one_mul]
  congr 1
  have hfun : (fun s ↦ Real.exp (-s - chi * Real.exp (-2 * s)) * pulse d s) =
      (Icc d (d + 1 / 4)).indicator (delayKernel 1 chi) := by
    funext s
    unfold pulse
    by_cases hs : s ∈ Icc d (d + 1 / 4)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      simp only [mul_one, delayKernel, neg_one_mul]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
  rw [hfun, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc]
  have hsub : Icc d (d + 1 / 4) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hd hend
  rw [inter_eq_right.mpr hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : d ≤ d + (1 / 4 : ℝ))]

theorem fading_delay_value (eta chi d : ℝ) (hd : 0 ≤ d) (hend : d + 1 / 4 ≤ 1) :
    eta * fadingScalar 1 chi (pulse d) 1 = delayValue eta chi d := by
  rw [fading_pulse chi d hd hend]
  exact (mul_assoc _ _ _).symm

end
end MindFormal.A695LearningValue.Direct
