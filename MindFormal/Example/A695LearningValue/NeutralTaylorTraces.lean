import MindFormal.Example.A695LearningValue.NeutralTaylorWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem x_initial_remainder (eps : ℝ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) : |x eps 0 0 i t-initialTarget i*t| ≤ t^2 := by
  have hi := (target_integrable eps 0 0 i ht.1).sub
    ((x_continuous eps 0 0 i).intervalIntegrable 0 t)
  have hh := integral_power_error
    (fun s ↦ target eps 0 0 i s-x eps 0 0 i s) (fun _ ↦ initialTarget i) 1 2 ht.1
    hi intervalIntegrable_const (by
      intro s hs
      have hs' : s ∈ Icc 0 (1 / 10) := ⟨hs.1,hs.2.trans ht.2⟩
      have hT := target_small eps i hs'
      have hx0 := (x_bounds eps 0 0 (by norm_num) i hs.1).1
      have hx := x_linear_upper eps 0 0 (by norm_num) i hs.1
      norm_num only [NNReal.coe_zero,zero_add] at hx
      rw [show target eps 0 0 i s-x eps 0 0 i s-initialTarget i =
        (target eps 0 0 i s-initialTarget i)-x eps 0 0 i s by ring]
      have he := abs_sub (target eps 0 0 i s-initialTarget i) (x eps 0 0 i s)
      rw [abs_of_nonneg hx0] at he
      norm_num only [pow_one]
      linarith)
  have he := x_integral eps 0 0 i ht.1
  simp only [initial_x,NNReal.coe_zero,ite_self,zero_add] at he
  rw [← he,intervalIntegral.integral_const] at hh
  norm_num only [Nat.cast_ofNat,sub_zero,smul_eq_mul] at hh
  calc
    |x eps 0 0 i t-initialTarget i*t| = |x eps 0 0 i t-t*initialTarget i| := by
      rw [mul_comm (initialTarget i) t]
    _ ≤ 2*t^2 / 2 := hh
    _ = t^2 := by ring

theorem r_initial_remainder (eps : ℝ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) : |r eps 0 0 i t-initialTarget i*t^2 / 2| ≤ t^3 := by
  have hf : IntervalIntegrable (fun s ↦ x eps 0 0 i s-r eps 0 0 i s) volume 0 t :=
    ((x_continuous eps 0 0 i).sub (r_continuous eps 0 0 i)).intervalIntegrable 0 t
  have hg : IntervalIntegrable (fun s : ℝ ↦ initialTarget i*s) volume 0 t := by
    exact (continuous_const.mul continuous_id).intervalIntegrable 0 t
  have hh := integral_power_error (fun s ↦ x eps 0 0 i s-r eps 0 0 i s)
    (fun s ↦ initialTarget i*s) 2 2 ht.1 hf hg (by
      intro s hs
      have hs' : s ∈ Icc 0 (1 / 10) := ⟨hs.1,hs.2.trans ht.2⟩
      have hx := x_initial_remainder eps i hs'
      have hr := r_quadratic_upper eps 0 0 (by norm_num) i hs.1
      norm_num only [NNReal.coe_zero,zero_mul,zero_add] at hr
      have hr0 := (r_bounds eps 0 0 (by norm_num) i hs.1).1
      rw [show x eps 0 0 i s-r eps 0 0 i s-initialTarget i*s =
        (x eps 0 0 i s-initialTarget i*s)-r eps 0 0 i s by ring]
      have he := abs_sub (x eps 0 0 i s-initialTarget i*s) (r eps 0 0 i s)
      rw [abs_of_nonneg hr0] at he
      nlinarith [sq_nonneg s])
  rw [← r_integral eps 0 0 i ht.1,intervalIntegral.integral_const_mul,integral_id] at hh
  norm_num only [zero_pow,sub_zero,Nat.cast_ofNat] at hh
  have hp := pow_nonneg ht.1 3
  convert hh.trans (show (2 : ℝ)*t^3 / 3 ≤ t^3 by nlinarith) using 2; ring

theorem cap_initial_remainder (eps : ℝ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) :
    |cap (r eps 0 0 i t)-(5 / 2)*initialTarget i*t^2| ≤ 7*t^3 := by
  have hr := r_quadratic_upper eps 0 0 (by norm_num) i ht.1
  norm_num only [NNReal.coe_zero,zero_mul,zero_add] at hr
  have hr0 := (r_bounds eps 0 0 (by norm_num) i ht.1).1
  have htt := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hrt : r eps 0 0 i t ≤ t/20 := by nlinarith
  have hrr := mul_le_mul hr hrt hr0 (by positivity : (0 : ℝ) ≤ t^2 / 2)
  have hsat : r eps 0 0 i t ≤ 1 / 25 := by nlinarith [ht.2]
  have hj := r_initial_remainder eps i ht
  have heq : cap (r eps 0 0 i t)-(5 / 2)*initialTarget i*t^2 =
      5*(r eps 0 0 i t-initialTarget i*t^2 / 2)-(125 / 2)*(r eps 0 0 i t)^2 := by
    rw [cap_polynomial hsat]
    ring
  rw [heq]
  have hh := abs_sub (5*(r eps 0 0 i t-initialTarget i*t^2 / 2))
    ((125 / 2)*(r eps 0 0 i t)^2)
  norm_num only [abs_mul,abs_sq] at hh
  nlinarith

theorem creditGap_initial_remainder (eps : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / 10)) : |creditGap eps 0 1 0 t-(5 / 8)*t^2| ≤ 14*t^3 := by
  have h0 := cap_initial_remainder eps 0 ht
  have h1 := cap_initial_remainder eps 1 ht
  norm_num [initialTarget] at h0 h1
  have heq : creditGap eps 0 1 0 t-(5 / 8)*t^2 =
      (cap (r eps 0 0 0 t)-t^2)-(cap (r eps 0 0 1 t)-(3 / 8)*t^2) := by
    unfold creditGap
    ring
  rw [heq]
  have hh := abs_sub (cap (r eps 0 0 0 t)-t^2) (cap (r eps 0 0 1 t)-(3 / 8)*t^2)
  linarith

end
end MindFormal.A695LearningValue.Neutral
