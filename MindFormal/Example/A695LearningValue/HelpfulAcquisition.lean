import MindFormal.Example.A695LearningValue.HelpfulWriter

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem w_nonnegative (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10) (i j : Fin 2) :
    0 ≤ w eps i j t := by
  apply integral_lower_from (K := 0) ht (w eps i j) (wd eps i j)
    (w_continuous eps i j) (wd_integrable eps i j le_rfl ht)
    (fun s hs ↦ w_increment eps i j hs.1 hs.2) (by rw [initial_w])
  intro s hs hw
  rw [wd_row eps hs.1 (fun z hz k ↦ hP z ⟨hz.1,hz.2.trans hs.2⟩ k)]
  have hq := (pulse_bounds eps i hs.1).1
  have hx := x_nonnegative eps i s
  have hS := add_nonneg (x_nonnegative eps 0 s) (x_nonnegative eps 1 s)
  have hE : 0 ≤ (9/16)*(R eps).pulse s i-(x eps 0 s+x eps 1 s)*w eps i j s := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hS hw.le]
  have hB : 0 ≤ x eps i s*(10-w eps i j s) :=
    mul_nonneg hx (by linarith)
  nlinarith

theorem writer_lower (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10)
    (i j : Fin 2) (hx : 1 / 5 ≤ x eps i t) (hw0 : 0 ≤ w eps i j t)
    (hw10 : w eps i j t ≤ 10) :
    198-(149/5)*w eps i j t ≤ wd eps i j t := by
  rw [wd_row eps ht hP]
  have hq := (pulse_bounds eps i ht).1
  have hS := mul_le_mul_of_nonneg_right (x_total eps ht) hw0
  have hB := mul_le_mul_of_nonneg_right hx (show 0 ≤ 10-w eps i j t by linarith)
  nlinarith

theorem writer_upper (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10)
    (hx : ∀ i, 1 / 5 ≤ x eps i t) (i j : Fin 2) (hw : 10 < w eps i j t) :
    wd eps i j t ≤ 0 := by
  rw [wd_row eps ht hP]
  have hq := (pulse_bounds eps i ht).2
  have hS : 2/5 ≤ x eps 0 t+x eps 1 t := by linarith [hx 0,hx 1]
  have hprod := mul_le_mul_of_nonneg_right hS (show 0 ≤ w eps i j t by linarith)
  have hB := mul_nonpos_of_nonneg_of_nonpos (x_nonnegative eps i t)
    (show 10-w eps i j t ≤ 0 by linarith)
  nlinarith

theorem early_w_upper (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10)
    (i j : Fin 2) : w eps i j t ≤ 10 := by
  apply integral_upper_from (K := 10) ht (w eps i j) (wd eps i j)
    (w_continuous eps i j) (wd_integrable eps i j le_rfl ht)
    (fun s hs ↦ w_increment eps i j hs.1 hs.2) (by rw [initial_w]; norm_num)
  intro s hs hw
  exact writer_upper eps hs.1
    (fun z hz k ↦ early_plateau eps k hz.1 (hz.2.trans (hs.2.trans ht1)))
    (fun k ↦ by linarith [(early_lower eps k hs.1 (hs.2.trans ht1)).1]) i j hw

def lowerW (t : ℝ) : ℝ := (990/149)*(1-Real.exp (-(149/5)*t))
def lowerD (t : ℝ) : ℝ := 198-(149/5)*lowerW t

theorem lowerW_deriv (t : ℝ) : HasDerivAt lowerW (lowerD t) t := by
  convert ((((hasDerivAt_id t).const_mul (-(149/5))).exp).const_sub 1).const_mul (990/149)
    using 1
  · rfl
  · dsimp [lowerW,lowerD]
    ring

theorem lowerW_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lowerW t ∧ lowerW t < 10 := by
  have he : Real.exp (-(149/5)*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-(149/5)*t)
  unfold lowerW
  constructor <;> nlinarith

/-- The exponential lower solution is obtained from full-II inequalities;
it is compared with every acquired relation, not assumed as a target path. -/
theorem w_lower (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, 1 / 5 ≤ x eps i s) (i j : Fin 2) :
    lowerW t ≤ w eps i j t := by
  have hdc : Continuous lowerD := by unfold lowerD lowerW; fun_prop
  have hh := integral_upper_from (K := 0) ht
    (fun s ↦ lowerW s-w eps i j s) (fun s ↦ lowerD s-wd eps i j s)
    ((continuous_iff_continuousAt.mpr (fun s ↦ (lowerW_deriv s).continuousAt)).sub
      (w_continuous eps i j))
    ((hdc.intervalIntegrable 0 t).sub (wd_integrable eps i j le_rfl ht))
    (by
      intro s hs
      rw [intervalIntegral.integral_sub (hdc.intervalIntegrable s t)
        (wd_integrable eps i j hs.1 hs.2)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ lowerW_deriv z)
        (hdc.intervalIntegrable s t)]
      linarith [w_increment eps i j hs.1 hs.2])
    (by rw [initial_w]; simp [lowerW]) (by
      intro s hs hp
      have hPs : ∀ z ∈ Icc 0 s, ∀ k, actualPresence (R eps) k z = 10 :=
        fun z hz k ↦ hP z ⟨hz.1,hz.2.trans hs.2⟩ k
      have hn := w_nonnegative eps hs.1 hPs i j
      have hu := (lowerW_bounds hs.1).2
      have hd := writer_lower eps hs.1 hPs i j (hx s hs i) hn (by linarith)
      dsimp [lowerD]
      linarith)
  linarith

theorem early_w_lower (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 10)
    (i j : Fin 2) : lowerW t ≤ w eps i j t :=
  w_lower eps ht (fun s hs k ↦ early_plateau eps k hs.1 (hs.2.trans ht1))
    (fun s hs k ↦ by linarith [(early_lower eps k hs.1 (hs.2.trans ht1)).1]) i j

theorem lowerW_at_stop : 61/10 < lowerW (1/10) := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 149/50) 4
  norm_num [Finset.sum_range_succ] at hh
  have he : Real.exp (-(149/50):ℝ) < 2/25 := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_lt (Real.exp_pos (149/50)) (by norm_num : (0:ℝ) < 2/25)).mpr (by
        linarith)
  unfold lowerW
  rw [show -(149/5:ℝ)*(1/10)=-(149/50) by ring]
  linarith

end
end MindFormal.A695LearningValue.Helpful
