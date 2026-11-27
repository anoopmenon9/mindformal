import MindFormal.Tools.A617Judgment.SupportTraceEnvelope
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory

theorem exp_square (c t : ℝ) : (Real.exp (-c*t))^2=Real.exp (-(2*c)*t) := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem polynomial_decay_integral_le {c T a b e : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    (∫ t in 0..T,(a+b*t+e*t^2)*Real.exp (-c*t)) ≤ a/c+b/c^2+2*e/c^3 := by
  have hi (A : ℝ) (n : ℕ) : IntervalIntegrable (fun t : ℝ ↦ A*(t^n*Real.exp (-c*t)))
      volume 0 T := by apply Continuous.intervalIntegrable; fun_prop
  have hid : (fun t : ℝ ↦ (a+b*t+e*t^2)*Real.exp (-c*t))=
      fun t ↦ a*(t^0*Real.exp (-c*t))+b*(t^1*Real.exp (-c*t))+e*(t^2*Real.exp (-c*t)) := by
    funext t; ring
  rw [hid,intervalIntegral.integral_add ((hi a 0).add (hi b 1)) (hi e 2),
    intervalIntegral.integral_add (hi a 0) (hi b 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [pow_zero,pow_one,one_mul]
  have h0 := mul_le_mul_of_nonneg_left (decay_integral_le hc hT) ha
  have h1 := mul_le_mul_of_nonneg_left (time_decay_integral_le hc hT) hb
  have h2 := mul_le_mul_of_nonneg_left (sq_time_decay_integral_le hc hT) he
  exact (add_le_add (add_le_add h0 h1) h2).trans_eq (by ring)

theorem blankX_integral_le {X γ e T : ℝ} (hX : 0 ≤ X) (hγ : 0 < γ) (hT : 0 ≤ T) :
    (∫ t in 0..T,blankXEnvelope X γ e t) ≤ X/γ+e*T := by
  unfold blankXEnvelope
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ ↦ X*Real.exp (-γ*t))).intervalIntegrable 0 T)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (decay_integral_le hγ hT) hX
  exact (add_le_add hh (le_refl (T*e))).trans_eq (by ring)

theorem blankX_sq_integral_le {X γ e T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    (∫ t in 0..T,(blankXEnvelope X γ e t)^2) ≤ X^2/γ+2*e^2*T := by
  have hm : (∫ t in 0..T,(blankXEnvelope X γ e t)^2) ≤
      ∫ t in 0..T,2*X^2*Real.exp (-(2*γ)*t)+2*e^2 := by
    apply intervalIntegral.integral_mono_on hT
      ((by unfold blankXEnvelope; fun_prop : Continuous (fun t : ℝ ↦ (blankXEnvelope X γ e
          t)^2)).intervalIntegrable 0 T)
      ((by fun_prop : Continuous (fun t : ℝ ↦ 2*X^2*Real.exp (-(2*γ)*t)+2*e^2)).intervalIntegrable
          0 T)
    intro t ht
    unfold blankXEnvelope
    rw [← exp_square]
    nlinarith [sq_nonneg (X*Real.exp (-γ*t)-e)]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ ↦ 2*X^2*Real.exp (-(2*γ)*t))).intervalIntegrable 0 T)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        at hm
  simp only [sub_zero,smul_eq_mul] at hm
  have hh := mul_le_mul_of_nonneg_left (decay_integral_le (by linarith : 0 < 2*γ) hT)
    (by positivity : 0 ≤ 2*X^2)
  have hid : 2*X^2*(1/(2*γ))=X^2/γ := by field_simp
  rw [hid] at hh
  linarith

theorem blankR_sq_integral_le {X lr c e T : ℝ} (hlr : 0 ≤ lr) (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t in 0..T,(blankREnvelope X lr c e t)^2) ≤
      X^2*(1/c+lr/c^2+lr^2/(2*c^3))+2*e^2*T := by
  have hm : (∫ t in 0..T,(blankREnvelope X lr c e t)^2) ≤
      ∫ t in 0..T,(2*X^2+(4*X^2*lr)*t+(2*X^2*lr^2)*t^2)*Real.exp (-(2*c)*t)+2*e^2 := by
    apply intervalIntegral.integral_mono_on hT
      ((by unfold blankREnvelope; fun_prop : Continuous (fun t : ℝ ↦ (blankREnvelope X lr c e
          t)^2)).intervalIntegrable 0 T)
      ((by fun_prop : Continuous (fun t : ℝ ↦
        (2*X^2+(4*X^2*lr)*t+(2*X^2*lr^2)*t^2)*Real.exp (-(2*c)*t)+2*e^2)).intervalIntegrable 0 T)
    intro t ht
    unfold blankREnvelope
    rw [← exp_square]
    nlinarith [sq_nonneg (X*(1+lr*t)*Real.exp (-c*t)-e)]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ ↦
      (2*X^2+(4*X^2*lr)*t+(2*X^2*lr^2)*t^2)*Real.exp (-(2*c)*t))).intervalIntegrable 0 T)
    intervalIntegrable_const,intervalIntegral.integral_const] at hm
  simp only [sub_zero,smul_eq_mul] at hm
  have hh := polynomial_decay_integral_le (by linarith : 0 < 2*c) hT
    (by positivity : 0 ≤ 2*X^2) (by positivity : 0 ≤ 4*X^2*lr) (by positivity : 0 ≤ 2*X^2*lr^2)
  have hid : 2*X^2/(2*c)+(4*X^2*lr)/(2*c)^2+2*(2*X^2*lr^2)/(2*c)^3=
      X^2*(1/c+lr/c^2+lr^2/(2*c^3)) := by field_simp; all_goals ring
  rw [hid] at hh
  linarith

end
end MindFormal.A617Judgment.SupportLearning
