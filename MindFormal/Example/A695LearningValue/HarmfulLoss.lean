import MindFormal.Example.A695LearningValue.HarmfulCount

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory

theorem second_first_decay (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ (ρ : ℝ)) :
    x eps ρ 1 t = Real.exp (-t)*itemStart ρ := by
  rw [x_shift eps ρ 1 le_rfl ht]
  have hi : (∫ u in (0 : ℝ)..t,Real.exp (-(t-u))*target eps ρ 1 u) = 0 := by
    calc
      _ = ∫ _u in (0 : ℝ)..t,(0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro u hu
        dsimp only
        rw [second_off_first eps ρ hu.1.le (hu.2.trans_le ht1),mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hi,add_zero,initial_x]
  norm_num [startActivity]

theorem second_middle_lower (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : (ρ : ℝ) ≤ t) (ht2 : t ≤ 2 * (ρ : ℝ)) :
    trough ρ + (7/100)*(t-(ρ : ℝ)) ≤ x eps ρ 1 t := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (f := fun _ : ℝ ↦ (7/100 : ℝ)) intervalIntegrable_const
    (x_drift_integrable eps ρ 1 ρ.property.1.le ht) (by
      intro u hu
      have hc := target_on_lower eps ρ 1 (by norm_num) (t := u)
        (by simpa using hu.1.le) (by norm_num; exact hu.2.trans_le ht2)
      norm_num [turn] at hc
      have hx := (abs_le.mp (x_limit_error eps ρ 1 (ρ.property.1.le.trans hu.1.le))).2
      norm_num [limitActivity] at hx
      linarith [hu.2,ρ.property.2])
  rw [← x_increment eps ρ 1 ρ.property.1.le ht,second_first_end,
    intervalIntegral.integral_const] at hh
  norm_num only [smul_eq_mul] at hh
  linarith

theorem second_before_last (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht2 : t ≤ 2 * (ρ : ℝ)) : need ρ < x eps ρ 1 t := by
  by_cases ht1 : t ≤ (ρ : ℝ)
  · have he := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show -(ρ : ℝ) ≤ -t by linarith)) (itemStart_positive ρ).le
    rw [← second_first_decay eps ρ ht ht1] at he
    have hz := second_first_decay eps ρ (t := (ρ : ℝ)) ρ.property.1.le le_rfl
    rw [second_first_end] at hz
    rw [← hz] at he
    exact (need_lt_trough ρ).trans_le he
  have hh := second_middle_lower eps ρ (not_le.mp ht1).le ht2
  have hn := need_lt_trough ρ
  linarith

def lossTime (eps : ℝ) (ρ : SmallPause) : ℝ :=
  2 * (ρ : ℝ)+Real.log (x eps ρ 1 (2 * (ρ : ℝ))/need ρ)

theorem lossTime_bounds (eps : ℝ) (ρ : SmallPause) (hρ : (ρ : ℝ) ≤ 1 / 100000) :
    2 * (ρ : ℝ) < lossTime eps ρ ∧ lossTime eps ρ < 3 * (ρ : ℝ) := by
  have hn := need_positive ρ
  have hx := second_before_last eps ρ (t := 2 * (ρ : ℝ)) (by linarith [ρ.property.1]) le_rfl
  have hp : 0 < x eps ρ 1 (2 * (ρ : ℝ))/need ρ := div_pos (hn.trans hx) hn
  have hlo : 1 < x eps ρ 1 (2 * (ρ : ℝ))/need ρ :=
    (lt_div_iff₀ hn).mpr (by simpa using hx)
  have he : Real.exp (ρ : ℝ) * Real.exp (-(ρ : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hdecay := second_last_decay eps ρ (t := 3 * (ρ : ℝ))
    (by linarith [ρ.property.1]) le_rfl
  rw [show -(3 * (ρ : ℝ)-2 * (ρ : ℝ))=-(ρ : ℝ) by ring] at hdecay
  have hm := mul_lt_mul_of_pos_left (second_endpoint_lost eps ρ hρ)
    (Real.exp_pos (ρ : ℝ))
  rw [hdecay,← mul_assoc,he,one_mul] at hm
  have hhi : x eps ρ 1 (2 * (ρ : ℝ))/need ρ < Real.exp (ρ : ℝ) :=
    (div_lt_iff₀ hn).mpr hm
  have hl := Real.log_pos hlo
  have hu := (Real.log_lt_iff_lt_exp hp).mpr hhi
  unfold lossTime
  constructor <;> linarith

theorem lossTime_equal (eps : ℝ) (ρ : SmallPause) (hρ : (ρ : ℝ) ≤ 1 / 100000) :
    x eps ρ 1 (lossTime eps ρ) = need ρ := by
  have hb := lossTime_bounds eps ρ hρ
  rw [second_last_decay eps ρ hb.1.le hb.2.le]
  have hx := second_before_last eps ρ (t := 2 * (ρ : ℝ)) (by linarith [ρ.property.1]) le_rfl
  have hn := need_positive ρ
  have hp : 0 < x eps ρ 1 (2 * (ρ : ℝ))/need ρ := div_pos (hn.trans hx) hn
  unfold lossTime
  rw [show -(2 * (ρ : ℝ)+Real.log (x eps ρ 1 (2 * (ρ : ℝ))/need ρ)-2 * (ρ : ℝ)) =
    -Real.log (x eps ρ 1 (2 * (ρ : ℝ))/need ρ) by ring,Real.exp_neg,Real.exp_log hp]
  field_simp [ne_of_gt (hn.trans hx),ne_of_gt hn]

/-- Equality, then immediate strict loss: the infimum of strict-loss
times is not misidentified as an attained strict crossing. -/
theorem last_interval_loss_iff (eps : ℝ) (ρ : SmallPause) (hρ : (ρ : ℝ) ≤ 1 / 100000)
    {t : ℝ} (ht : 2 * (ρ : ℝ) ≤ t) (ht3 : t ≤ 3 * (ρ : ℝ)) :
    x eps ρ 1 t < need ρ ↔ lossTime eps ρ < t := by
  have hb := lossTime_bounds eps ρ hρ
  have he := lossTime_equal eps ρ hρ
  rw [second_last_decay eps ρ hb.1.le hb.2.le] at he
  rw [second_last_decay eps ρ ht ht3,← he]
  have hx : 0 < x eps ρ 1 (2 * (ρ : ℝ)) :=
    (need_positive ρ).trans (second_before_last eps ρ
      (t := 2 * (ρ : ℝ)) (by linarith [ρ.property.1]) le_rfl)
  rw [mul_lt_mul_iff_left₀ hx,Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

end
end MindFormal.A695LearningValue.Harmful
