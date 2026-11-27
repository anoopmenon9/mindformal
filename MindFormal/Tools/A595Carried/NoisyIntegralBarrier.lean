import MindFormal.Tools.A595Carried.IntegralBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

theorem noisy_integral_upper {H K b : ℝ} (hH : 0≤ H) (w D M : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume 0 H)
    (inc : ∀ a∈Icc 0 H,w H-w a=(∫ s in a..H,D s)+(M H-M a))
    (start : w 0≤ K) (inward : ∀ s∈Icc 0 H,K<w s → D s≤ 0)
    (noise : ∀ s∈Icc 0 H,|M s|≤ b) : w H≤ K+2*b := by
  have h := barrier_upper_le (b := b) hH (fun s ↦ w s-K) D (fun _ ↦ 0) M
    (hw.sub continuous_const).continuousOn hD intervalIntegrable_const
    (fun _ _ ↦ le_rfl) noise
    (fun a ha _ ↦ by simpa only [sub_sub_sub_cancel_right] using (inc a ha).le)
    (fun s hs hp ↦ inward s hs (by linarith)) (by linarith)
  simp only [intervalIntegral.integral_zero,zero_add] at h
  linarith

theorem noisy_integral_lower {H K b : ℝ} (hH : 0≤ H) (w D M : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume 0 H)
    (inc : ∀ a∈Icc 0 H,w H-w a=(∫ s in a..H,D s)+(M H-M a))
    (start : K≤ w 0) (inward : ∀ s∈Icc 0 H,w s<K → 0≤ D s)
    (noise : ∀ s∈Icc 0 H,|M s|≤ b) : K-2*b≤ w H := by
  have h := noisy_integral_upper (K := -K) hH (fun s ↦ -w s)
    (fun s ↦ -D s) (fun s ↦ -M s) hw.neg hD.neg
    (fun a ha ↦ by rw [intervalIntegral.integral_neg]; linarith [inc a ha])
    (by linarith) (fun s hs hp ↦ by have := inward s hs (by linarith); linarith)
    (fun s hs ↦ by simpa only [abs_neg] using noise s hs)
  linarith

end
end MindFormal.A595Carried
