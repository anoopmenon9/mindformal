import MindFormal.Tools.A908NativePairs.StepConvolution
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false
set_option linter.style.longLine false

/-! The unit-rate exponential convolution restarted at an interior time:
on a window where the target lies between two constants, the convolution
at t is its value at the window start, discounted, plus the window's own
contribution between those constants. Numerical exponential facts used by
the 11.6, 11.7 and 11.9 witnesses. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.A908NativePairs

/-- Restart at a: with L ≤ T ≤ U on (a,t), the unit-rate convolution at t lies
between e^{-(t-a)}m(a) + L(1-e^{-(t-a)}) and e^{-(t-a)}m(a) + U(1-e^{-(t-a)}). -/
theorem expConv_restart {x₀ a t L U : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (h : ∀ w ∈ Ioo a t, L ≤ T w ∧ T w ≤ U) :
    Real.exp (-(t - a)) * expConv 1 x₀ T a + L * (1 - Real.exp (-(t - a))) ≤
        expConv 1 x₀ T t ∧
      expConv 1 x₀ T t ≤
        Real.exp (-(t - a)) * expConv 1 x₀ T a + U * (1 - Real.exp (-(t - a))) := by
  have hT1 : IntervalIntegrable T volume 0 a :=
    hT.mono_set (by rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat)
  have hT2 : IntervalIntegrable T volume a t :=
    hT.mono_set (by rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl)
  have p2 := phase_integral_bounds (t := t) hat hT2 h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hT1.continuousOn_mul (by fun_prop : ContinuousOn (fun w ↦ Real.exp (-1 * (t - w))) _))
    (hT2.continuousOn_mul (by fun_prop : ContinuousOn (fun w ↦ Real.exp (-1 * (t - w))) _))
  have hfac : ∫ w in (0 : ℝ)..a, Real.exp (-1 * (t - w)) * T w =
      Real.exp (-(t - a)) * ∫ w in (0 : ℝ)..a, Real.exp (-1 * (a - w)) * T w := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w _
    simp only
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have ea : expConv 1 x₀ T a = Real.exp (-1 * a) * x₀ +
      1 * ∫ w in (0 : ℝ)..a, Real.exp (-1 * (a - w)) * T w := expConv_eq 1 x₀ T a
  have et : expConv 1 x₀ T t = Real.exp (-1 * t) * x₀ +
      1 * ∫ w in (0 : ℝ)..t, Real.exp (-1 * (t - w)) * T w := expConv_eq 1 x₀ T t
  have hexp : Real.exp (-1 * t) = Real.exp (-(t - a)) * Real.exp (-1 * a) := by
    rw [← Real.exp_add]; ring_nf
  rw [et, ← hsplit, hfac, hexp]
  rw [ea]
  simp only [sub_self, neg_zero, Real.exp_zero, one_mul] at p2 ⊢
  constructor <;> nlinarith [p2.1, p2.2, Real.exp_pos (-(t - a))]

/-- The upper restart in its max form: at most max(m(a), U). -/
theorem expConv_restart_max {x₀ a t U : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (h0 : ∀ w ∈ Ioo a t, 0 ≤ T w)
    (h : ∀ w ∈ Ioo a t, T w ≤ U) :
    expConv 1 x₀ T t ≤ max (expConv 1 x₀ T a) U := by
  have hr := (expConv_restart (x₀ := x₀) (L := 0) ha hat hT
    (fun w hw ↦ ⟨h0 w hw, h w hw⟩)).2
  have he0 := Real.exp_pos (-(t - a))
  have he1 : Real.exp (-(t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm1 := le_max_left (expConv 1 x₀ T a) U
  have hm2 := le_max_right (expConv 1 x₀ T a) U
  nlinarith

/-- e^{-3} < 1/20. -/
theorem exp_neg_three_lt : Real.exp (-3) < 1 / 20 := by
  have h := Real.add_one_le_exp (3 : ℝ)
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (20 : ℝ) < Real.exp 3 := by
    rw [h2]
    have hp : (0 : ℝ) < 2.718 := by norm_num
    have := pow_lt_pow_left₀ he hp.le (by norm_num : (3 : ℕ) ≠ 0)
    nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
  norm_num
  linarith

/-- e^{-6} < 1/400. -/
theorem exp_neg_six_lt : Real.exp (-6) < 1 / 400 := by
  have h : Real.exp (-6) = Real.exp (-3) * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have h3 := exp_neg_three_lt
  have hp := Real.exp_pos (-3)
  rw [h]
  nlinarith

/-- Exponentials of nonpositive arguments are at most one. -/
theorem exp_nonpos_le_one {z : ℝ} (hz : z ≤ 0) : Real.exp z ≤ 1 :=
  Real.exp_le_one_iff.mpr hz

/-- e^{-s} ≤ e^{-3} for s ≥ 3. -/
theorem exp_neg_le_of_ge {s c : ℝ} (h : c ≤ s) : Real.exp (-s) ≤ Real.exp (-c) :=
  Real.exp_le_exp.mpr (by linarith)

end
end MindFormal.A910SearchReturns
