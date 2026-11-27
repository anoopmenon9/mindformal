import MindFormal.Example.ExaminationEndings.ValueAllowance
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Strict numeric release margins for the named held-presence value
comparison. ValueAllowance pays its complete omitted dynamics before
these facts can be used on the original history. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory

theorem reference_early_one : (117/125:ℝ) ≤ referenceValue true 1 := by
  let f := fun s : ℝ ↦ Real.exp (-(1/10:ℝ)*(1-s))*earlyDelivery s
  have hf : Continuous f := by
    exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(1/10:ℝ)*(1-s))).mul
      smooth_deliveries.1.continuous
  have hsmall : (9/25:ℝ) ≤ ∫ s in (1/10:ℝ)..(9/10), f s := by
    have hm : (∫ _s in (1/10:ℝ)..(9/10), (9/20:ℝ)) ≤
        ∫ s in (1/10:ℝ)..(9/10), f s := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hf.intervalIntegrable _ _)
      intro s hs
      have hb := delivery_bump_plateau hs
      have he : (9/10:ℝ) ≤ Real.exp (-(1/10:ℝ)*(1-s)) := by
        linarith [Real.add_one_le_exp (-(1/10:ℝ)*(1-s)), hs.1]
      dsimp [f, earlyDelivery]
      rw [hb]
      nlinarith
    norm_num at hm
    exact hm
  have hm : (∫ s in (1/10:ℝ)..(9/10), f s) ≤ ∫ s in (0:ℝ)..1, f s := by
    apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    · filter_upwards [] with s
      exact mul_nonneg (Real.exp_pos _).le (by have h := (delivery_bounds s).1.1; linarith)
    · exact hf.intervalIntegrable _ _
  change (117/125:ℝ) ≤ expConv (1/10) 1 earlyDelivery 1
  rw [expConv_eq]
  have he : (9/10:ℝ) ≤ Real.exp (-(1/10:ℝ)*1) := by
    linarith [Real.add_one_le_exp (-(1/10:ℝ)*1)]
  change (117/125:ℝ) ≤ Real.exp (-(1/10:ℝ)*1)*1+(1/10)*(∫ s in (0:ℝ)..1, f s)
  linarith

theorem reference_late_one : referenceValue false 1 ≤ (101/110:ℝ) := by
  have hk : ∀ s ∈ Icc (0:ℝ) 1, lateDelivery s = 1/10 := by
    intro s hs
    have hz := delivery_bump_zero (t := s-1) (by intro h; linarith [h.1, hs.2])
    simp [lateDelivery, hz]
  change expConv (1/10) 1 lateDelivery 1 ≤ _
  rw [expConv_eq]
  have hi : (∫ s in (0:ℝ)..1, Real.exp (-(1/10:ℝ)*(1-s))*lateDelivery s) =
      (1/10:ℝ)*(∫ s in (0:ℝ)..1, Real.exp (-(1/10:ℝ)*(1-s))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    dsimp only
    rw [hk s hs]
    ring
  rw [hi]
  have he : Real.exp (-(1/10:ℝ)) ≤ 10/11 := by
    have hp := Real.add_one_le_exp (1/10:ℝ)
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11/10) (by linarith)).trans_eq
      (by norm_num)
  have hkernel := expKernel_integral (by norm_num : (0:ℝ)<1/10) (1:ℝ)
  norm_num only [mul_one] at *
  nlinarith

theorem reference_early_two : referenceValue true 2 ≤ (89/100:ℝ) := by
  let k := fun s : ℝ ↦ Real.exp (-(1/10:ℝ)*(2-s))
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hi : (∫ s in (0:ℝ)..2, k s*earlyDelivery s) =
      (1/10:ℝ)*(∫ s in (0:ℝ)..2, k s)+
        (2/5:ℝ)*(∫ s in (0:ℝ)..2, k s*deliveryBump s) := by
    have hf1 : IntervalIntegrable (fun s : ℝ ↦ k s*(1/10)) volume 0 2 :=
      (hk.mul continuous_const).intervalIntegrable _ _
    have hf2 : IntervalIntegrable (fun s : ℝ ↦ k s*(2/5)*deliveryBump s) volume 0 2 :=
      ((hk.mul continuous_const).mul
        (deliveryBump.contDiff (n := (⊤:ℕ∞))).continuous).intervalIntegrable _ _
    simp only [earlyDelivery, mul_add, ← mul_assoc]
    rw [intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_mul_const]
    congr 1
    · ring
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hb : (∫ s in (0:ℝ)..2, k s*deliveryBump s) ≤ 1 := by
    have hz : (∫ s in (1:ℝ)..2, k s*deliveryBump s) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le (by norm_num : (1:ℝ)≤2)] at hs
      rw [delivery_bump_zero (by intro h; linarith [h.2, hs.1]), mul_zero]
    have hf (a b : ℝ) : IntervalIntegrable (fun s ↦ k s*deliveryBump s) volume a b :=
      (hk.mul (deliveryBump.contDiff (n := (⊤:ℕ∞))).continuous).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 1) (hf 1 2), hz, add_zero]
    have hm : (∫ s in (0:ℝ)..1, k s*deliveryBump s) ≤ ∫ _s in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hf _ _) intervalIntegrable_const
      intro s hs
      have he : k s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
      nlinarith [deliveryBump.le_one (x := s), deliveryBump.nonneg (x := s),
        Real.exp_pos (-(1/10:ℝ)*(2-s))]
    simpa using hm
  have he : Real.exp (-(1/10:ℝ)*2) ≤ 5/6 := by
    have hp := Real.add_one_le_exp (1/5:ℝ)
    norm_num only [show -(1/10:ℝ)*2 = -(1/5:ℝ) by norm_num]
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6/5) (by linarith)).trans_eq
      (by norm_num)
  have hkernel := expKernel_integral (by norm_num : (0:ℝ)<1/10) (2:ℝ)
  change expConv (1/10) 1 earlyDelivery 2 ≤ _
  rw [expConv_eq]
  change Real.exp (-(1/10:ℝ)*2)*1+(1/10)*(∫ s in (0:ℝ)..2, k s*earlyDelivery s) ≤ _
  rw [hi]
  change (1/10:ℝ)*(∫ s in (0:ℝ)..2, k s) = _ at hkernel
  nlinarith

end
end MindFormal.ExaminationEndings.EndingCandidate
