import MindFormal.Tools.A595Carried.IntegralBarrier

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory

theorem integral_upper_from {a H K : ℝ} (haH : a ≤ H) (w D : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume a H)
    (inc : ∀ s ∈ Icc a H, w H - w s = ∫ z in s..H, D z)
    (start : w a ≤ K) (inward : ∀ s ∈ Icc a H, K < w s → D s ≤ 0) : w H ≤ K := by
  have hh := barrier_upper_le (b := 0) haH (fun s ↦ w s-K) D (fun _ ↦ 0) (fun _ ↦ 0)
    (hw.sub continuous_const).continuousOn hD intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun s hs _ ↦ by simpa only [sub_sub_sub_cancel_right,sub_self,add_zero] using (inc s hs).le)
    (fun s hs hp ↦ inward s hs (by linarith)) (by linarith)
  simpa using hh

theorem integral_lower_from {a H K : ℝ} (haH : a ≤ H) (w D : ℝ → ℝ)
    (hw : Continuous w) (hD : IntervalIntegrable D volume a H)
    (inc : ∀ s ∈ Icc a H, w H - w s = ∫ z in s..H, D z)
    (start : K ≤ w a) (inward : ∀ s ∈ Icc a H, w s < K → 0 ≤ D s) : K ≤ w H := by
  have hh := integral_upper_from (K := -K) haH (fun s ↦ -w s) (fun s ↦ -D s)
    hw.neg hD.neg (fun s hs ↦ by rw [intervalIntegral.integral_neg]; linarith [inc s hs])
    (by linarith) (fun s hs hp ↦ by have := inward s hs (by linarith); linarith)
  linarith

end
end MindFormal.A695LearningValue
