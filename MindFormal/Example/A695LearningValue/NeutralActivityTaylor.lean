import MindFormal.Example.A695LearningValue.NeutralTaylorWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem x_start_remainder (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    |x eps winner a i t-x eps winner a i 0| ≤ 2*t := by
  have hi := (target_integrable eps winner a i ht).sub
    ((x_continuous eps winner a i).intervalIntegrable 0 t)
  have hh := integral_power_error (fun s ↦ target eps winner a i s-x eps winner a i s)
    (fun _ ↦ 0) 0 2 ht hi intervalIntegrable_const (by
      intro s hs
      have hT := target_bounds eps winner a i s
      have hx := x_bounds eps winner a ha i hs.1
      simp only [sub_zero,pow_zero,mul_one]
      rw [abs_le]
      constructor <;> linarith)
  have he : x eps winner a i t-x eps winner a i 0 =
      ∫ s in (0 : ℝ)..t,target eps winner a i s-x eps winner a i s := by
    linarith [x_integral eps winner a i ht]
  rw [he]
  simpa only [intervalIntegral.integral_zero,sub_zero,Nat.cast_zero,zero_add,pow_one,
    div_one] using hh

theorem r_start_remainder (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |r eps winner a i t-x eps winner a i 0*t| ≤ 2*t^2 := by
  have ha1 : (a : ℝ) ≤ 1 := by linarith
  have hf : IntervalIntegrable (fun s ↦ x eps winner a i s-r eps winner a i s) volume 0 t :=
    ((x_continuous eps winner a i).sub
    (r_continuous eps winner a i)).intervalIntegrable 0 t
  have hh := integral_power_error (fun s ↦ x eps winner a i s-r eps winner a i s)
    (fun _ ↦ x eps winner a i 0) 1 3 ht.1 hf intervalIntegrable_const (by
      intro s hs
      have hx := x_start_remainder eps winner a ha1 i hs.1
      have hr := r_quadratic_upper eps winner a ha1 i hs.1
      have hr0 := (r_bounds eps winner a ha1 i hs.1).1
      have hs1 : s ≤ 1 / 10 := hs.2.trans ht.2
      have hr1 : r eps winner a i s ≤ s := by
        nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs1),
          mul_le_mul_of_nonneg_right ha hs.1]
      rw [show x eps winner a i s-r eps winner a i s-x eps winner a i 0 =
        (x eps winner a i s-x eps winner a i 0)-r eps winner a i s by ring]
      have he := abs_sub (x eps winner a i s-x eps winner a i 0) (r eps winner a i s)
      rw [abs_of_nonneg hr0] at he
      norm_num only [pow_one]
      linarith)
  rw [← r_integral eps winner a i ht.1,intervalIntegral.integral_const] at hh
  norm_num only [sub_zero,smul_eq_mul,Nat.cast_ofNat] at hh
  have he : |r eps winner a i t-x eps winner a i 0*t| ≤ 3*t^2/2 := by
    simpa only [mul_comm t (x eps winner a i 0)] using hh
  exact he.trans (by nlinarith [sq_nonneg t])

theorem cap_start_remainder (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |cap (r eps winner a i t)-5*x eps winner a i 0*t| ≤ 11*t^2 := by
  have ha1 : (a : ℝ) ≤ 1 := by linarith
  have hr0 := (r_bounds eps winner a ha1 i ht.1).1
  have hr := r_quadratic_upper eps winner a ha1 i ht.1
  have hrt : r eps winner a i t ≤ (51 / 1000)*t := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_right ha ht.1]
  have hrr := mul_self_le_mul_self hr0 hrt
  have hsat : r eps winner a i t ≤ 1/25 := by nlinarith [ht.2]
  have hj := r_start_remainder eps winner a ha i ht
  have heq : cap (r eps winner a i t)-5*x eps winner a i 0*t =
      5*(r eps winner a i t-x eps winner a i 0*t)-(125/2)*(r eps winner a i t)^2 := by
    rw [cap_polynomial hsat]
    ring
  rw [heq]
  have hh := abs_sub (5*(r eps winner a i t-x eps winner a i 0*t))
    ((125/2)*(r eps winner a i t)^2)
  norm_num only [abs_mul,abs_sq] at hh
  nlinarith

theorem creditGap_start_remainder (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1 / 1000) (hne : other ≠ winner)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 10)) :
    |creditGap eps winner other a t-5*(a : ℝ)*t| ≤ 22*t^2 := by
  have hw := cap_start_remainder eps winner a ha winner ht
  have ho := cap_start_remainder eps winner a ha other ht
  rw [initial_x,ite_eq_left rfl] at hw
  rw [initial_x,ite_eq_right hne,mul_zero,zero_mul,sub_zero] at ho
  have hh := abs_sub (cap (r eps winner a winner t)-5*(a : ℝ)*t)
    (cap (r eps winner a other t))
  have heq : creditGap eps winner other a t-5*(a : ℝ)*t =
      (cap (r eps winner a winner t)-5*(a : ℝ)*t)-cap (r eps winner a other t) := by
    unfold creditGap
    ring
  rw [heq]
  linarith

end
end MindFormal.A695LearningValue.Neutral
