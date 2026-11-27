import MindFormal.Tools.ActivityConvolution
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory

/-- Integral form of the scalar upper barrier, with no differentiability
assumption on the full native target. -/
theorem integral_cap {a t c : ℝ} (hat : a ≤ t) (f D : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (heq : ∀ s ∈ Icc a t, f t-f s = ∫ u in s..t, D u)
    (hstart : f a ≤ c) (hpos : ∀ s ∈ Icc a t, c < f s → D s ≤ 0) : f t ≤ c := by
  have h := barrier_upper_le (b := 0) hat (fun s ↦ f s-c) D (fun _ ↦ 0) (fun _ ↦ 0)
    (hf.sub continuousOn_const) hD intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun s hs _ ↦ by simpa using (heq s hs).le)
    (fun s hs hp ↦ hpos s hs (by linarith)) (by linarith)
  simpa using h

/-- Splitting the actual target convolution at a nonnegative time retains
its exact entering value and the full subsequent target. -/
theorem convolution_restart {ν x0 a t : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) :
    expConv ν x0 T t = Real.exp (-ν*(t-a))*expConv ν x0 T a +
      ν*∫ w in a..t, Real.exp (-ν*(t-w))*T w := by
  have hTa := hT.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc le_rfl hat)
  have hTat := hT.mono_set (by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl)
  have hIa := hTa.continuousOn_mul (by fun_prop : ContinuousOn (fun w ↦ Real.exp (ν*w)) (uIcc 0 a))
  have hIat := hTat.continuousOn_mul
    (by fun_prop : ContinuousOn (fun w ↦ Real.exp (ν*w)) (uIcc a t))
  have hprod : Real.exp (-ν*(t-a))*Real.exp (-ν*a) = Real.exp (-ν*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hker : (∫ w in a..t, Real.exp (-ν*(t-w))*T w) =
      Real.exp (-ν*t)*∫ w in a..t, Real.exp (ν*w)*T w := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w _
    have hE : Real.exp (-ν*(t-w)) = Real.exp (-ν*t)*Real.exp (ν*w) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [hE]
    ring
  unfold expConv
  rw [← intervalIntegral.integral_add_adjacent_intervals hIa hIat, hker, ← mul_assoc, hprod]
  ring

theorem kernel_window {ν a t : ℝ} (hν : ν ≠ 0) :
    ν*(∫ w in a..t, Real.exp (-ν*(t-w))) = 1-Real.exp (-ν*(t-a)) := by
  have hd (w : ℝ) : HasDerivAt (fun w ↦ Real.exp (-ν*(t-w))/ν)
      (Real.exp (-ν*(t-w))) w := by
    have hlin : HasDerivAt (fun w ↦ -ν*(t-w)) ν w := by
      simpa using ((hasDerivAt_id w).const_sub t).const_mul (-ν)
    convert hlin.exp.div_const ν using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hd w)
    ((by fun_prop : Continuous fun w ↦ Real.exp (-ν*(t-w))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  field_simp

/-- The restarted integral is monotone in its target on the whole
window; the endpoint expression is the exact constant-target solution. -/
theorem convolution_lower {ν x0 a t c : ℝ} {T : ℝ → ℝ}
    (hν : 0 < ν) (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hlo : ∀ w ∈ Icc a t, c ≤ T w) :
    c+(expConv ν x0 T a-c)*Real.exp (-ν*(t-a)) ≤ expConv ν x0 T t := by
  have hTat := hT.mono_set (by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl)
  have hi : (∫ w in a..t, Real.exp (-ν*(t-w))*c) ≤
      ∫ w in a..t, Real.exp (-ν*(t-w))*T w := by
    apply intervalIntegral.integral_mono_on hat
    · exact (by fun_prop : Continuous fun w ↦ Real.exp (-ν*(t-w))*c).intervalIntegrable _ _
    · exact hTat.continuousOn_mul (by fun_prop)
    · intro w hw
      exact mul_le_mul_of_nonneg_left (hlo w hw) (Real.exp_pos _).le
  rw [convolution_restart ha hat hT]
  have h := mul_le_mul_of_nonneg_left hi hν.le
  rw [intervalIntegral.integral_mul_const] at h
  have hk := kernel_window (a := a) (t := t) hν.ne'
  rw [← mul_assoc, hk] at h
  nlinarith

end
end MindFormal.ChoicePreparations.Cycle
