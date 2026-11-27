import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

/-- A one-sided original-innovation estimate with an integrated positive
forcing bill. Negative drift need not be bounded in magnitude. -/
theorem noisy_upper_bill {a t b start : ℝ} (hat : a ≤ t)
    (w D ξ F : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hF : IntervalIntegrable F volume a t) (hF0 : ∀ u ∈ Icc a t, 0 ≤ F u)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ v in u..t, D v) + (ξ t - ξ u))
    (hstart : w a ≤ start) (hstart0 : 0 ≤ start)
    (hupper : ∀ u ∈ Icc a t, 0 ≤ w u → D u ≤ F u) :
    w t ≤ start+(∫ u in a..t,F u)+2*b := by
  have hh := barrier_upper_le hat (fun u ↦ w u-start) D F ξ
    (hw.sub continuousOn_const) hD hF hF0 hξ
    (fun u hu _ ↦ by simpa only [sub_sub_sub_cancel_right] using (hinc u hu).le)
    (fun u hu hp ↦ hupper u hu (by linarith)) (sub_nonpos.mpr hstart)
  linarith

/-- A signed coordinate with nonnegative damping. The innovation is its
original continuous accumulated path; it is never differentiated. -/
theorem noisy_dissipation_bound {a t b F : ℝ} (hat : a ≤ t)
    (w D ξ loss forcing : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a t)) (hD : IntervalIntegrable D volume a t)
    (hξ : ∀ u ∈ Icc a t, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc a t, w t - w u = (∫ v in u..t, D v) + (ξ t - ξ u))
    (hF : 0 ≤ F) (hf : ∀ u ∈ Icc a t, |forcing u| ≤ F)
    (hl : ∀ u ∈ Icc a t, 0 ≤ loss u)
    (he : ∀ u ∈ Icc a t, D u = forcing u - loss u * w u) :
    |w t| ≤ |w a|+F*(t-a)+2*b := by
  have upper : w t-|w a| ≤ F*(t-a)+2*b := by
    have hh := barrier_upper_le hat (fun u ↦ w u-|w a|) D (fun _ ↦ F) ξ
      (hw.sub continuousOn_const) hD intervalIntegrable_const
      (fun _ _ ↦ hF) hξ
      (fun u hu _ ↦ by simpa only [sub_sub_sub_cancel_right] using (hinc u hu).le)
      (fun u hu hp ↦ by
        rw [he u hu]
        have hw0 : 0 ≤ w u := by linarith [abs_nonneg (w a)]
        exact (sub_le_self _ (mul_nonneg (hl u hu) hw0)).trans (abs_le.mp (hf u hu)).2)
      (sub_nonpos.mpr (le_abs_self _))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
  have lower : -w t-|w a| ≤ F*(t-a)+2*b := by
    have hh := barrier_upper_le hat (fun u ↦ -w u-|w a|) (fun u ↦ -D u)
      (fun _ ↦ F) (fun u ↦ -ξ u)
      (hw.neg.sub continuousOn_const) hD.neg intervalIntegrable_const
      (fun _ _ ↦ hF) (fun u hu ↦ by simpa only [abs_neg] using hξ u hu)
      (fun u hu _ ↦ by
        rw [intervalIntegral.integral_neg]
        linarith [hinc u hu])
      (fun u hu hp ↦ by
        rw [he u hu]
        have hw0 : w u ≤ 0 := by linarith [abs_nonneg (w a)]
        have hlw : loss u*w u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hl u hu) hw0
        linarith [(abs_le.mp (hf u hu)).1])
      (by linarith [neg_le_abs (w a)])
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end MindFormal.RetellingSeparation
