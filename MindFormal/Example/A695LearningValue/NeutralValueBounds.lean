import MindFormal.Example.A695LearningValue.NeutralValueEquation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem creditRate_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : |creditRate eps winner a i t| ≤ 5 := by
  have hx := x_bounds eps winner a ha i ht
  have hr := r_bounds eps winner a ha i ht
  have hs : 0 ≤ capSlope (r eps winner a i t) ∧ capSlope (r eps winner a i t) ≤ 5 := by
    unfold capSlope
    exact ⟨le_max_right _ _,max_le (by linarith) (by norm_num)⟩
  have hdiff : |x eps winner a i t-r eps winner a i t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  unfold creditRate
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_mul hs.2 hdiff (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem residual_error (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    |residual eps winner a t-1| ≤ (51/5)*‖V eps winner a t‖ := by
  have hb (i : Fin 2) :
      |(creditRate eps winner a i t-cap (r eps winner a i t))*v eps winner a i t| ≤
        (51/10)*‖V eps winner a t‖ := by
    have hc := presence_bounds eps winner a i t
    have hrate := creditRate_bound eps winner a ha i ht
    have hv : |v eps winner a i t| ≤ ‖V eps winner a t‖ := by
      exact norm_le_pi_norm (V eps winner a t) i
    have ha' : |creditRate eps winner a i t-cap (r eps winner a i t)| ≤ 51/10 := by
      have hh := abs_sub (creditRate eps winner a i t) (cap (r eps winner a i t))
      rw [abs_of_nonneg hc.1] at hh
      linarith
    rw [abs_mul]
    exact mul_le_mul ha' hv (abs_nonneg _) (by norm_num)
  unfold residual
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ i,|(creditRate eps winner a i t-cap (r eps winner a i t))*v eps winner a i t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2,(51/10)*‖V eps winner a t‖ := Finset.sum_le_sum (fun i _ ↦ hb i)
    _ = _ := by simp; ring

theorem residual_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    |residual eps winner a t| ≤ 1+(51/5)*‖V eps winner a t‖ := by
  have hh := abs_add_le (residual eps winner a t-1) (1:ℝ)
  norm_num only [sub_add_cancel,abs_one] at hh
  linarith [residual_error eps winner a ha ht]

theorem VD_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖VD eps winner a t‖ ≤ (1/100000)+(51/500000)*‖V eps winner a t‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |vd eps winner a i t| ≤ _
  have hc := presence_bounds eps winner a i t
  have hd := residual_bound eps winner a ha ht
  unfold vd
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10000),
    abs_of_nonneg hc.1]
  have hh := mul_le_mul hc.2 hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
  nlinarith

theorem value_bound (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖V eps winner a t‖ ≤ (5/51)*(Real.exp ((51/500000)*t)-1) := by
  have hc : Continuous (V eps winner a) := continuous_pi (v_continuous eps winner a)
  have hd : Continuous (VD eps winner a) := continuous_pi (vd_continuous eps winner a)
  have hineq (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖V eps winner a s‖ ≤ (0:ℝ)+(1/100000)*s+
        (51/500000)*(∫ z in (0:ℝ)..s,‖V eps winner a z‖) := by
    rw [V_integral eps winner a hs.1]
    have hh := (intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := VD eps winner a) hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (hd.intervalIntegrable _ _).norm
        ((continuous_const.add (continuous_const.mul hc.norm)).intervalIntegrable 0 s)
        (fun z hz ↦ VD_bound eps winner a ha hz.1))
    simp only [Pi.add_apply,Pi.mul_apply] at hh
    have hiF : IntervalIntegrable (fun _z : ℝ ↦ (1/100000 : ℝ)) volume 0 s :=
      intervalIntegrable_const
    have hiC : IntervalIntegrable (fun z : ℝ ↦ (51/500000)*‖V eps winner a z‖)
        volume 0 s := (hc.norm.const_mul (51/500000)).intervalIntegrable 0 s
    rw [intervalIntegral.integral_add hiF hiC,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hh
    simpa only [sub_zero,smul_eq_mul,zero_add,mul_comm s] using hh
  have hh := le_affine_exp_of_le_add_integral
    (A := 0) (c := 51/500000) (F := 1/100000) (H := t)
    (by norm_num) (by norm_num) hc.norm (fun _ ↦ norm_nonneg _) hineq t ⟨ht,le_rfl⟩
  norm_num only [zero_mul,zero_add] at hh
  convert hh using 1; ring

theorem exp_value_window : Real.exp (51/250000:ℝ) < 2001/2000 := by
  have hh := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 51/250000) (by norm_num : (51/250000:ℝ) < 1)
  exact hh.trans_lt (by norm_num)

theorem surprise_window (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 2) :
    99/100 < residual eps winner a t ∧ residual eps winner a t < 2001/2000 := by
  have he := abs_le.mp (residual_error eps winner a ha ht.1)
  have hv := value_bound eps winner a ha ht.1
  have hx : Real.exp ((51/500000)*t) ≤ Real.exp (51/250000:ℝ) :=
    Real.exp_le_exp.mpr (by linarith [ht.2])
  constructor <;> nlinarith [exp_value_window]

end
end MindFormal.A695LearningValue.Neutral
