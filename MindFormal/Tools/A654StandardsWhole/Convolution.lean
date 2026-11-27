import MindFormal.Tools.PiecewiseComparison

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory

theorem exp_negative_bound {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by linarith)
  linarith [Real.add_one_le_exp x]

theorem convolution_constant {rate : ℝ} (hr : 0 < rate) (start target t : ℝ) :
    expConv rate start (fun _ ↦ target) t =
      Real.exp (-rate * t) * start + target * (1 - Real.exp (-rate * t)) := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have h := expKernel_integral hr t
  calc
    _ = Real.exp (-rate * t) * start +
        target * (rate * ∫ w in (0 : ℝ)..t, Real.exp (-rate * (t - w))) := by ring
    _ = _ := by rw [h]

/-- An upper cell bound pays its full kernel mass; the early cell pays
only its length. No pointwise independence or target path is supplied. -/
theorem convolution_late_upper {T : ℝ → ℝ} {t cut start a b : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ cut) (hct : cut ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : IntervalIntegrable T volume 0 t)
    (early : ∀ s ∈ Icc 0 cut, T s ≤ a)
    (late : ∀ s ∈ Icc cut t, T s ≤ b) :
    expConv 1 start T t ≤ Real.exp (-t) * start + a * cut + b := by
  let f := fun s ↦ Real.exp (-(t - s)) * T s
  have hfc : Continuous (fun s : ℝ ↦ Real.exp (-(t - s))) := by fun_prop
  have hf : IntervalIntegrable f volume 0 t := hT.continuousOn_mul hfc.continuousOn
  have he := hf.mono_set (by
    rw [uIcc_of_le hc,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hct)
  have hl := hf.mono_set (by
    rw [uIcc_of_le hct,uIcc_of_le ht]; exact Icc_subset_Icc hc le_rfl)
  have h1 : (∫ s in (0 : ℝ)..cut, f s) ≤ a * cut := by
    have hi := intervalIntegral.integral_mono_on hc he
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 cut) ?_
    · simpa [mul_comm] using hi
    intro s hs
    dsimp [f]
    calc
      _ ≤ Real.exp (-(t - s)) * a :=
        mul_le_mul_of_nonneg_left (early s hs) (Real.exp_pos _).le
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by linarith [hs.2])) ha
      _ = a := one_mul a
  have h2 : (∫ s in cut..t, f s) ≤ b := by
    have hi := intervalIntegral.integral_mono_on hct hl
      ((hfc.mul_const b).intervalIntegrable cut t)
      (fun s hs ↦ mul_le_mul_of_nonneg_left (late s hs) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at hi
    have hk := expKernel_cell (by norm_num : (0 : ℝ) < 1) t cut t
    norm_num only [neg_mul,one_mul,sub_self,neg_zero,Real.exp_zero] at hk
    rw [hk] at hi
    nlinarith [Real.exp_pos (-(t - cut))]
  rw [expConv_eq]
  norm_num only [one_mul,neg_mul,neg_neg]
  change Real.exp (-t) * start + ∫ s in (0 : ℝ)..t, f s ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals he hl]
  linarith

/-- A nonnegative target with a late lower cell gives a finite explicit
lower read. The early trajectory is retained and charged by its sign. -/
theorem convolution_late_lower {T : ℝ → ℝ} {t cut start b : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ cut) (hct : cut ≤ t)
    (hT : IntervalIntegrable T volume 0 t)
    (early : ∀ s ∈ Icc 0 cut, 0 ≤ T s)
    (late : ∀ s ∈ Icc cut t, b ≤ T s) :
    Real.exp (-t) * start + b * (1 - Real.exp (-(t - cut))) ≤ expConv 1 start T t := by
  let f := fun s ↦ Real.exp (-(t - s)) * T s
  have hfc : Continuous (fun s : ℝ ↦ Real.exp (-(t - s))) := by fun_prop
  have hf : IntervalIntegrable f volume 0 t := hT.continuousOn_mul hfc.continuousOn
  have he := hf.mono_set (by
    rw [uIcc_of_le hc,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hct)
  have hl := hf.mono_set (by
    rw [uIcc_of_le hct,uIcc_of_le ht]; exact Icc_subset_Icc hc le_rfl)
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..cut, f s :=
    intervalIntegral.integral_nonneg hc (fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (early s hs))
  have h2 : b * (1 - Real.exp (-(t - cut))) ≤ ∫ s in cut..t, f s := by
    have hi := intervalIntegral.integral_mono_on hct
      ((hfc.mul_const b).intervalIntegrable cut t) hl
      (fun s hs ↦ mul_le_mul_of_nonneg_left (late s hs) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at hi
    have hk := expKernel_cell (by norm_num : (0 : ℝ) < 1) t cut t
    norm_num only [neg_mul,one_mul,sub_self,neg_zero,Real.exp_zero] at hk
    rw [hk] at hi
    linarith
  rw [expConv_eq]
  norm_num only [one_mul,neg_mul,neg_neg]
  change _ ≤ Real.exp (-t) * start + ∫ s in (0 : ℝ)..t, f s
  rw [← intervalIntegral.integral_add_adjacent_intervals he hl]
  linarith

end
end MindFormal.A654StandardsWhole
