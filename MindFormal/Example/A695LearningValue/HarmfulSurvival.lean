import MindFormal.Example.A695LearningValue.HarmfulEndpoint

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem target_on_lower (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3)
    {t : ℝ} (ht : (k : ℝ) * (ρ : ℝ) ≤ t)
    (ht1 : t < ((k : ℝ) + 1) * (ρ : ℝ)) :
    3/20 - (ρ : ℝ) ≤ target eps ρ (turn k) t := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans ht
  have ht3 : t ≤ 3 * (ρ : ℝ) := by
    have hkr : (k : ℝ)+1 ≤ 3 := by exact_mod_cast hk
    exact ht1.le.trans (mul_le_mul_of_nonneg_right hkr ρ.property.1.le)
  have hP := phase_pool_bounds eps ρ ht0 ht3
  have hcoef : 0 ≤ 1/5 - (ρ : ℝ) := by linarith [ρ.property.2]
  have hprod := mul_le_mul_of_nonneg_left hP.2 hcoef
  have hw := mul_nonneg (Sx_bounds eps ρ ht0).1
    (w_nonnegative eps ρ ht0 ht3 (turn k) 0)
  have hshare : 1/5 - (ρ : ℝ) ≤
      (1 + Sx eps ρ t * w eps ρ (turn k) 0 t) / phasePool eps ρ t := by
    apply (le_div_iff₀ (by linarith [hP.1] : 0 < phasePool eps ρ t)).mpr
    have hprod' := mul_le_mul_of_nonneg_left ht3 hcoef
    nlinarith [ρ.property.1]
  rw [target_on eps ρ k hk ht ht1]
  linarith

def firstSlope (ρ : SmallPause) (k : ℕ) : ℝ :=
  if k = 1 then -(3/40 + 4*(ρ : ℝ)) else 3/40 - 5*(ρ : ℝ)

theorem first_segment_lower (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3)
    {s t : ℝ} (hs : (k : ℝ) * (ρ : ℝ) ≤ s) (hst : s ≤ t)
    (ht : t ≤ ((k : ℝ) + 1) * (ρ : ℝ)) :
    firstSlope ρ k * (t-s) ≤ x eps ρ 0 t - x eps ρ 0 s := by
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans hs
  rw [x_increment eps ρ 0 hs0 hst]
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hst
    (f := fun _ : ℝ ↦ firstSlope ρ k) intervalIntegrable_const
    (x_drift_integrable eps ρ 0 hs0 hst) (by
      intro u hu
      have hu0 := hs0.trans hu.1.le
      have hu3 : u ≤ 3*(ρ : ℝ) := by
        have hkr : (k : ℝ)+1 ≤ 3 := by exact_mod_cast hk
        exact (hu.2.le.trans ht).trans (mul_le_mul_of_nonneg_right hkr ρ.property.1.le)
      have hx := (abs_le.mp (x_limit_error eps ρ 0 hu0)).2
      norm_num [limitActivity] at hx
      by_cases hk1 : k = 1
      · simp only [firstSlope,ite_eq_left hk1]
        linarith [(target_bounds eps ρ 0 u).1]
      have hturn : turn k = 0 := by
        interval_cases k
        · norm_num [turn]
        · exact False.elim (hk1 rfl)
        · norm_num [turn]
      have hc := target_on_lower eps ρ k hk (hs.trans hu.1.le) (hu.2.trans_le ht)
      rw [hturn] at hc
      simp only [firstSlope,ite_eq_right hk1]
      linarith)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh

theorem first_survives_bound (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    itemStart ρ - 9*(ρ : ℝ)^2 ≤ x eps ρ 0 t := by
  have hp : 0 ≤ 3/40 - 5*(ρ : ℝ) := by linarith [ρ.property.2]
  have hfirst := first_segment_lower eps ρ 0 (by norm_num) (s := 0) (t := (ρ : ℝ))
    (by norm_num) ρ.property.1.le (by norm_num)
  rw [initial_x] at hfirst
  norm_num only [firstSlope,startActivity,show (0 : Fin 3) ≠ 2 by decide,ite_false] at hfirst
  have hmiddle {s : ℝ} (hs : (ρ : ℝ) ≤ s) (hs2 : s ≤ 2*(ρ : ℝ)) :
      itemStart ρ - 9*(ρ : ℝ)^2 ≤ x eps ρ 0 s := by
    have hh := first_segment_lower eps ρ 1 (by norm_num) (s := (ρ : ℝ)) (t := s)
      (by norm_num) hs (by norm_num; exact hs2)
    norm_num only [firstSlope,ite_true] at hh
    have hlen := mul_le_mul_of_nonneg_left hs2
      (show 0 ≤ 3/40 + 4*(ρ : ℝ) by linarith [ρ.property.1])
    nlinarith
  by_cases ht1 : t ≤ (ρ : ℝ)
  · have hh := first_segment_lower eps ρ 0 (by norm_num) (s := 0) (t := t)
      (by norm_num) ht (by norm_num; exact ht1)
    rw [initial_x] at hh
    norm_num only [firstSlope,startActivity,show (0 : Fin 3) ≠ 2 by decide,ite_false,sub_zero] at hh
    nlinarith [mul_nonneg hp ht,sq_nonneg (ρ : ℝ)]
  by_cases ht2 : t ≤ 2*(ρ : ℝ)
  · exact hmiddle (not_le.mp ht1).le ht2
  have hh := first_segment_lower eps ρ 2 (by norm_num) (s := 2*(ρ : ℝ)) (t := t)
    (by norm_num) (not_le.mp ht2).le (by norm_num; exact ht3)
  norm_num only [firstSlope,show (2 : ℕ) ≠ 1 by decide,ite_false] at hh
  nlinarith [hmiddle (s := 2*(ρ : ℝ)) (by linarith [ρ.property.1]) le_rfl,
    mul_nonneg hp (sub_nonneg.mpr (not_le.mp ht2).le)]

theorem trough_bounds (ρ : SmallPause) : 7/100 ≤ trough ρ ∧ trough ρ ≤ 3/40 := by
  have hρ := ρ.property.1
  have hρ1 : |(ρ : ℝ)| ≤ 1 := by rw [abs_of_pos hρ]; linarith [ρ.property.2]
  have he := Real.one_le_exp hρ.le
  have he1 := Real.abs_exp_sub_one_le (x := (ρ : ℝ)) hρ1
  rw [abs_of_pos hρ,abs_of_nonneg (sub_nonneg.mpr he)] at he1
  have hp : 0 < Real.exp (ρ : ℝ)+1 := by linarith
  unfold trough
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [ρ.property.2]
  · apply (div_le_iff₀ hp).mpr
    linarith

theorem first_retained (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    trough ρ < x eps ρ 0 t := by
  have hE := Real.add_one_le_exp (ρ : ℝ)
  have hprod := mul_le_mul_of_nonneg_right hE (trough_positive ρ).le
  have hclear : 9*(ρ : ℝ)^2 < (ρ : ℝ) * trough ρ := by
    have hb := mul_le_mul_of_nonneg_left (trough_bounds ρ).1 ρ.property.1.le
    have hu := mul_le_mul_of_nonneg_left ρ.property.2 ρ.property.1.le
    nlinarith [ρ.property.1]
  have hh := first_survives_bound eps ρ ht ht3
  unfold itemStart at hh
  nlinarith

theorem need_positive (ρ : SmallPause) : 0 < need ρ := by
  have hh := (trough_bounds ρ).1
  have hu := mul_le_mul_of_nonneg_left ρ.property.2 ρ.property.1.le
  unfold need chi
  nlinarith [ρ.property.2]

end
end MindFormal.A695LearningValue.Harmful
