import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

theorem expConv_constant (ν x c t : ℝ) (hν : 0 < ν) :
    expConv ν x (fun _ ↦ c) t = Real.exp (-ν * t) * x + (1 - Real.exp (-ν * t)) * c := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  rw [← mul_assoc, expKernel_integral hν t]

theorem expConv_lower {ν x c t : ℝ} {f : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hx : c ≤ x) (hi : IntervalIntegrable f volume 0 t)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, c ≤ f s) : c ≤ expConv ν x f t := by
  have hm := expConv_mono hν ht hx intervalIntegrable_const hi hf
  rw [expConv_constant ν c c t hν] at hm
  nlinarith

theorem expConv_zero_target {ν t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, f s = 0) : expConv ν 0 f t = 0 := by
  unfold expConv
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (ν * s) * f s) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        change Real.exp (ν * s) * f s = 0
        rw [hf s hs, mul_zero]
      _ = 0 := by simp
  rw [hi]
  ring

end
end MindFormal.CompanionNoisePilot
