import MindFormal.Tools.A617Judgment.EpisodeAveragedRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
set_option linter.style.header false

/-! The centered coefficient is integrated against the moving averaged row.
The endpoint and total variation costs are charged separately. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open scoped Topology

theorem cumulative_mul_variation_bound {T J K V : ℝ} (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (c w : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 T)
    (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hprimitive : ∀ t ∈ Icc 0 T, |∫ s in 0..t, c s| ≤ J)
    (hvalue : |w T| ≤ K) (hvariation : (∫ s in 0..T, |deriv w s|) ≤ V) :
    |∫ s in 0..T, c s*w s| ≤ J*(K+V) := by
  let p : ℝ → ℝ := fun t ↦ ∫ s in 0..t, c s
  have hp : AbsolutelyContinuousOnInterval p 0 T :=
    hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hderiv : (∫ s in 0..T, deriv p s*w s) = ∫ s in 0..T, c s*w s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hc.ae_hasDerivAt_integral] with s hs hsI
    rw [(hs (uIoc_subset_uIcc hsI) 0 left_mem_uIcc).deriv]
  have hparts := hp.integral_mul_deriv_eq_deriv_mul hw
  rw [hderiv] at hparts
  have hp0 : p 0 = 0 := by simp [p]
  rw [hp0,zero_mul,sub_zero] at hparts
  have hid : (∫ s in 0..T, c s*w s) = p T*w T-∫ s in 0..T, p s*deriv w s := by
    linarith
  have hpi : IntervalIntegrable (fun s ↦ p s*deriv w s) volume 0 T :=
    hw.intervalIntegrable_deriv.continuousOn_mul hp.continuousOn
  have habs : |∫ s in 0..T, p s*deriv w s| ≤ J*V := by
    calc
      _ ≤ ∫ s in 0..T, |p s*deriv w s| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ p s*deriv w s) hT)
      _ ≤ ∫ s in 0..T, J*|deriv w s| := by
        apply intervalIntegral.integral_mono_on hT hpi.abs
          (hw.intervalIntegrable_deriv.abs.const_mul J)
        intro s hs
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hprimitive s hs) (abs_nonneg _)
      _ = J*(∫ s in 0..T, |deriv w s|) := intervalIntegral.integral_const_mul _ _
      _ ≤ J*V := mul_le_mul_of_nonneg_left hvariation hJ
  have hendpoint : |p T*w T| ≤ J*K := by
    rw [abs_mul]
    exact mul_le_mul (hprimitive T ⟨hT,le_rfl⟩) hvalue (abs_nonneg _) hJ
  rw [hid]
  exact (abs_sub _ _).trans (by nlinarith)

end
end MindFormal.A617Judgment
