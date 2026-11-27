import MindFormal.Example.A695LearningValue.HarmfulBounds
import MindFormal.Tools.A695LearningValue.PowerIntegral

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def Sx (eps : ℝ) (ρ : SmallPause) (t : ℝ) : ℝ :=
  x eps ρ 0 t+x eps ρ 1 t+x eps ρ 2 t

def drive (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (t : ℝ) : ℝ :=
  input i+(R eps ρ).pulse t i

def wd (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) (t : ℝ) : ℝ :=
  (1/100)*actualPresence (R eps ρ) j t*actualError (R eps ρ) i t+
    (99/100)*x eps ρ i t*(actualPresence (R eps ρ) j t-w eps ρ i j t)

theorem wd_original (eps : ℝ) (ρ : SmallPause) (i j : Fin 3) (t : ℝ) :
    assembledDrift (R eps ρ).data ((R eps ρ).input t) ((R eps ρ).pulse t)
      ((R eps ρ).state t) (.inl (i,j))=wd eps ρ i j t := by
  rw [actual_writer_drift]
  norm_num [actualGain,writerFactor,wd,R,mind,Holding.withClock,data,
    RationalMind.toInstance,EquationInstance.drift,x,w]

theorem w_increment (eps : ℝ) (ρ : SmallPause) (i j : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    w eps ρ i j t-w eps ρ i j s=∫ z in s..t,wd eps ρ i j z := by
  have hh := zeroReference_increment (R eps ρ) rfl hs hst (.inl (i,j))
  simpa only [wd_original,w,mindRelation] using hh

theorem wd_integrable (eps : ℝ) (ρ : SmallPause) (i j : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (wd eps ρ i j) volume s t := by
  simpa only [wd_original] using physicalGlobal_drift_coordinate_integrable
    (R eps ρ) (.inl (i,j)) hs hst

theorem columns_equal (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j k : Fin 3) :
    w eps ρ i j t=w eps ρ i k t := by
  have hone (j k : Fin 3) : w eps ρ i j t-w eps ρ i k t ≤ 0 := by
    apply integral_upper_from (K := 0) ht
      (fun s ↦ w eps ρ i j s-w eps ρ i k s) (fun s ↦ wd eps ρ i j s-wd eps ρ i k s)
      ((w_continuous eps ρ i j).sub (w_continuous eps ρ i k))
      ((wd_integrable eps ρ i j le_rfl ht).sub (wd_integrable eps ρ i k le_rfl ht))
      (by
        intro s hs
        rw [intervalIntegral.integral_sub (wd_integrable eps ρ i j hs.1 hs.2)
          (wd_integrable eps ρ i k hs.1 hs.2)]
        linarith [w_increment eps ρ i j hs.1 hs.2,w_increment eps ρ i k hs.1 hs.2])
      (by rw [initial_w,initial_w]; norm_num)
    intro s hs hp
    have he : wd eps ρ i j s-wd eps ρ i k s=
        -(99/100)*x eps ρ i s*(w eps ρ i j s-w eps ρ i k s) := by
      unfold wd
      rw [early_plateau eps ρ j hs.1 (hs.2.trans ht1),
        early_plateau eps ρ k hs.1 (hs.2.trans ht1)]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (x_nonnegative eps ρ i s)) hp.le
  linarith [hone j k,hone k j]

theorem pulse_bounds (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (R eps ρ).pulse t i ∧ (R eps ρ).pulse t i ≤ 1 := by
  rw [physicalGlobal_pulse_eq _ ⟨t,ht⟩ t ⟨ht,le_rfl⟩]
  rcases historyPulse_binary ((R eps ρ).pause true)
      (((R eps ρ).toFinite ⟨t,ht⟩).coupledHistory true).val t i with h | h <;>
    simp_all

theorem drive_bounds (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ drive eps ρ i t ∧ drive eps ρ i t ≤ 4 := by
  have hq := pulse_bounds eps ρ i ht
  unfold drive input
  split_ifs <;> constructor <;> linarith

theorem error_row (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) :
    actualError (R eps ρ) i t=drive eps ρ i t-Sx eps ρ t*w eps ρ i j t := by
  have he (k : Fin 3) := columns_equal eps ρ ht ht1 i k j
  unfold actualError
  have hd : (R eps ρ).data.drive ((R eps ρ).input t i) ((R eps ρ).pulse t i)
      (mindValue ((R eps ρ).state t) i)=drive eps ρ i t := by
    rw [R_input]
    norm_num [drive,R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
  rw [hd]
  change drive eps ρ i t-∑ k,w eps ρ i k t*x eps ρ k t=_
  simp only [he,sum_three,Sx]
  ring

theorem wd_row (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) :
    wd eps ρ i j t=(1/100)*drive eps ρ i t+(99/100)*x eps ρ i t-
      ((1/100)*Sx eps ρ t+(99/100)*x eps ρ i t)*w eps ρ i j t := by
  unfold wd
  rw [early_plateau eps ρ j ht ht1,error_row eps ρ ht ht1 i j]
  ring

theorem Sx_bounds (eps : ℝ) (ρ : SmallPause) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Sx eps ρ t ∧ Sx eps ρ t ≤ 1 :=
  ⟨by unfold Sx; linarith [x_nonnegative eps ρ 0 t,x_nonnegative eps ρ 1 t,
    x_nonnegative eps ρ 2 t],x_total eps ρ ht⟩

theorem w_nonnegative (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) : 0 ≤ w eps ρ i j t := by
  apply integral_lower_from (K := 0) ht (w eps ρ i j) (wd eps ρ i j)
    (w_continuous eps ρ i j) (wd_integrable eps ρ i j le_rfl ht)
    (fun s hs ↦ w_increment eps ρ i j hs.1 hs.2) (by rw [initial_w])
  intro s hs hw
  rw [wd_row eps ρ hs.1 (hs.2.trans ht1)]
  have hl : 0 ≤ (1/100)*Sx eps ρ s+(99/100)*x eps ρ i s := by
    nlinarith [(Sx_bounds eps ρ hs.1).1,x_nonnegative eps ρ i s]
  have hm := mul_nonpos_of_nonneg_of_nonpos hl hw.le
  linarith [(drive_bounds eps ρ i hs.1).1,x_nonnegative eps ρ i s]

theorem w_linear_upper (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) : w eps ρ i j t ≤ 2*t := by
  have hc : Continuous (fun s : ℝ ↦ w eps ρ i j s-2*s) :=
    (w_continuous eps ρ i j).sub (by fun_prop)
  have hh := integral_upper_from (K := 0) ht
    (fun s ↦ w eps ρ i j s-2*s) (fun s ↦ wd eps ρ i j s-2) hc
    ((wd_integrable eps ρ i j le_rfl ht).sub intervalIntegrable_const)
    (by
      intro s hs
      rw [intervalIntegral.integral_sub (wd_integrable eps ρ i j hs.1 hs.2)
        intervalIntegrable_const,intervalIntegral.integral_const]
      norm_num only [smul_eq_mul]
      linarith [w_increment eps ρ i j hs.1 hs.2])
    (by rw [initial_w]; norm_num) (by
      intro s hs _
      rw [wd_row eps ρ hs.1 (hs.2.trans ht1)]
      have hl : 0 ≤ (1/100)*Sx eps ρ s+(99/100)*x eps ρ i s := by
        nlinarith [(Sx_bounds eps ρ hs.1).1,x_nonnegative eps ρ i s]
      have hm := mul_nonneg hl (w_nonnegative eps ρ hs.1 (hs.2.trans ht1) i j)
      linarith [(drive_bounds eps ρ i hs.1).2,x_upper eps ρ i hs.1])
  linarith

theorem wd_first_error (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) (i j : Fin 3) :
    |wd eps ρ i j t-((1/100)*drive eps ρ i t+(99/100)*startActivity ρ i)| ≤ 3*t := by
  rw [wd_row eps ρ ht ht1,abs_le]
  have hx := abs_le.mp (x_start_error eps ρ i ht)
  have hl : 0 ≤ (1/100)*Sx eps ρ t+(99/100)*x eps ρ i t := by
    nlinarith [(Sx_bounds eps ρ ht).1,x_nonnegative eps ρ i t]
  have hu : (1/100)*Sx eps ρ t+(99/100)*x eps ρ i t ≤ 1 := by
    linarith [(Sx_bounds eps ρ ht).2,x_upper eps ρ i ht]
  have hwl := w_nonnegative eps ρ ht ht1 i j
  have hwu := w_linear_upper eps ρ ht ht1 i j
  have hprod := mul_le_mul hu hwu hwl (by norm_num : (0:ℝ) ≤ 1)
  have hpn := mul_nonneg hl hwl
  constructor <;> nlinarith

end
end MindFormal.A695LearningValue.Harmful
