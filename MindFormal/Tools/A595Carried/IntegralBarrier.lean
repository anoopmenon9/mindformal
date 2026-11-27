import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

theorem integral_upper {H K : ℝ} (hH : 0≤ H) (w D : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume 0 H)
    (inc : ∀ a∈Icc 0 H,w H-w a=∫ s in a..H,D s)
    (start : w 0≤ K) (inward : ∀ s∈Icc 0 H,K<w s → D s≤ 0) : w H≤ K := by
  have h := barrier_upper_le (b := 0) hH (fun s ↦ w s-K) D (fun _ ↦ 0) (fun _ ↦ 0)
    (hw.sub continuous_const).continuousOn hD intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a ha _ ↦ by simpa only [sub_sub_sub_cancel_right,sub_self,add_zero] using (inc a ha).le)
    (fun s hs hp ↦ inward s hs (by linarith)) (by linarith)
  simpa using h

theorem integral_lower {H K : ℝ} (hH : 0≤ H) (w D : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume 0 H)
    (inc : ∀ a∈Icc 0 H,w H-w a=∫ s in a..H,D s)
    (start : K≤ w 0) (inward : ∀ s∈Icc 0 H,w s<K → 0≤ D s) : K≤ w H := by
  have h := integral_upper (K := -K) hH (fun s ↦ -w s) (fun s ↦ -D s)
    hw.neg hD.neg (fun a ha ↦ by rw [intervalIntegral.integral_neg]; linarith [inc a ha])
    (by linarith) (fun s hs hp ↦ by have := inward s hs (by linarith); linarith)
  linarith

end
end MindFormal.A595Carried
