import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.longLine false

/-! The two explicitly evaluated filters and the signed leading writes in
RC5.4--7. These are calculus facts; identification with a complete acquired
run is a separate obligation of the example. -/
namespace MindFormal.A595Carried.OmissionLeading
noncomputable section
open Set MeasureTheory

def Z0 (t : ℝ) : ℝ := 1-Real.exp (-t)
def Z1 (t : ℝ) : ℝ := 1-(1+t)*Real.exp (-t)
def J01 (t : ℝ) : ℝ :=
  t-9/4+(t+3)*Real.exp (-t)-(t/2+3/4)*Real.exp (-2*t)
def J11 (t : ℝ) : ℝ :=
  t-11/4+2*(t+2)*Real.exp (-t)-(t^2/2+3*t/2+5/4)*Real.exp (-2*t)
def net (β t : ℝ) : ℝ := (β*J11 t-2*(1-β)*J01 t)/8
def rate (β t : ℝ) : ℝ := (β*(Z1 t)^2-2*(1-β)*Z0 t*Z1 t)/8

theorem derivative_Z0 (t : ℝ) : HasDerivAt Z0 (Real.exp (-t)) t := by
  convert (((hasDerivAt_id t).neg).exp.const_sub 1) using 1
  · rfl
  · simp

theorem derivative_Z1 (t : ℝ) : HasDerivAt Z1 (t*Real.exp (-t)) t := by
  convert ((((hasDerivAt_id t).const_add 1).mul
    (((hasDerivAt_id t).neg).exp)).const_sub 1) using 1
  · rfl
  · dsimp only [Pi.neg_apply,id_eq]
    ring

theorem derivative_J01 (t : ℝ) : HasDerivAt J01 (Z0 t*Z1 t) t := by
  have h1 := (((hasDerivAt_id t).neg).exp)
  have h2 := (((hasDerivAt_id t).const_mul (-2)).exp)
  have hh := (((hasDerivAt_id t).sub_const (9/4)).add
    (((hasDerivAt_id t).add_const 3).mul h1)).sub
      ((((hasDerivAt_id t).div_const 2).add_const (3/4)).mul h2)
  convert hh using 1
  · funext s
    simp only [J01]
    congr 2
  · dsimp [Z0,Z1]
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring

theorem derivative_J11 (t : ℝ) : HasDerivAt J11 ((Z1 t)^2) t := by
  have h1 := (((hasDerivAt_id t).neg).exp)
  have h2 := (((hasDerivAt_id t).const_mul (-2)).exp)
  have hp := ((((hasDerivAt_id t).pow 2).div_const 2).add
    (((hasDerivAt_id t).const_mul 3).div_const 2)).add_const (5/4)
  have hh := (((hasDerivAt_id t).sub_const (11/4)).add
    ((((hasDerivAt_id t).add_const 2).const_mul 2).mul h1)).sub (hp.mul h2)
  convert hh using 1
  · funext s
    simp only [J11]
    congr 2
  · dsimp [Z1]
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring

theorem integrals (t : ℝ) :
    (∫ s in (0:ℝ)..t,Z0 s*Z1 s)=J01 t ∧
      (∫ s in (0:ℝ)..t,(Z1 s)^2)=J11 t := by
  have hc0 : Continuous Z0 := by unfold Z0; fun_prop
  have hc1 : Continuous Z1 := by unfold Z1; fun_prop
  constructor
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ derivative_J01 s) ((hc0.mul hc1).intervalIntegrable 0 t)
    norm_num [J01] at h ⊢
    exact h
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ derivative_J11 s) ((hc1.pow 2).intervalIntegrable 0 t)
    norm_num [J11] at h ⊢
    exact h

theorem net_integral (β t : ℝ) : (∫ s in (0:ℝ)..t,rate β s)=net β t := by
  have h01 : IntervalIntegrable (fun s ↦ Z0 s*Z1 s) volume 0 t := by
    exact (by unfold Z0 Z1; fun_prop : Continuous (fun s ↦ Z0 s*Z1 s)).intervalIntegrable 0 t
  have h11 : IntervalIntegrable (fun s ↦ (Z1 s)^2) volume 0 t := by
    exact (by unfold Z1; fun_prop : Continuous (fun s ↦ (Z1 s)^2)).intervalIntegrable 0 t
  have he : rate β=(fun s ↦ (β*(Z1 s)^2-(2*(1-β))*(Z0 s*Z1 s))/8) := by
    funext s
    unfold rate
    ring
  rw [he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (h11.const_mul _) (h01.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    (integrals t).1,(integrals t).2]
  rfl

theorem filters_positive {t : ℝ} (ht : 0 < t) :
    0<Z1 t ∧ Z1 t<Z0 t ∧ Z0 t<1 := by
  have he : 1+t<Real.exp t := by
    simpa only [add_comm] using Real.add_one_lt_exp ht.ne'
  have hp := Real.exp_pos (-t)
  have hi : Real.exp t*Real.exp (-t)=1 := by
    rw [← Real.exp_add]; simp
  have h := mul_lt_mul_of_pos_right he hp
  dsimp only [Z0,Z1]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · linarith

theorem decrease_rate {t : ℝ} (ht : 0 < t) : rate (1/2) t<0 := by
  have h := filters_positive ht
  have hp := mul_pos h.1 (sub_pos.mpr h.2.1)
  have hs := sq_pos_of_pos h.1
  dsimp only [rate]
  nlinarith

theorem exp_ten : Real.exp (-10)<1/20000 ∧ Real.exp (-20)<1/400000000 := by
  have h : (1957/720:ℝ)≤Real.exp 1 := by
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh ⊢
    linarith
  have h10 : (20000:ℝ)<Real.exp 10 := by
    calc
      (20000:ℝ)<(1957/720)^10 := by norm_num
      _≤(Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) h 10
      _=Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have h20 : (400000000:ℝ)<Real.exp 20 := by
    calc
      (400000000:ℝ)=20000^2 := by norm_num
      _<(Real.exp 10)^2 := pow_lt_pow_left₀ h10 (by norm_num) (by norm_num)
      _=Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · rw [Real.exp_neg]
    simpa only [one_div] using
      (inv_lt_inv₀ (Real.exp_pos 10) (by norm_num : (0:ℝ)<20000)).mpr h10
  · rw [Real.exp_neg]
    simpa only [one_div] using
      (inv_lt_inv₀ (Real.exp_pos 20) (by norm_num : (0:ℝ)<400000000)).mpr h20

theorem ten_margins : net (1/2) 10< -1/2 ∧ 3/5<net (9/10) 10 := by
  have h10 := exp_ten.1
  have h20 := exp_ten.2
  have h10p := Real.exp_pos (-10)
  have h20p := Real.exp_pos (-20)
  norm_num [net,J01,J11] at ⊢
  constructor <;> linarith

theorem tail_filter : AntitoneOn (fun t : ℝ ↦ (1+t)*Real.exp (-t)) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1+t)*Real.exp (-t)) (Ici 0))
    (by intro t _; fun_prop)
  intro t ht
  rw [interior_Ici] at ht
  change 0 < t at ht
  have hd : HasDerivAt (fun t : ℝ ↦ (1+t)*Real.exp (-t)) (-t*Real.exp (-t)) t := by
    convert (((hasDerivAt_id t).const_add 1).mul
      (((hasDerivAt_id t).neg).exp)) using 1
    · rfl
    · dsimp only [Pi.neg_apply,id_eq]
      ring
  rw [hd.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht]) (Real.exp_pos _).le

theorem increase_rate {t : ℝ} (ht : 10 ≤ t) : 0<rate (9/10) t := by
  have hp := filters_positive (by linarith : 0<t)
  have hh := tail_filter (by norm_num : (10:ℝ)∈Ici 0)
    (show t∈Ici 0 from by change 0 ≤ t; linarith) ht
  have he := exp_ten.1
  have hz : 19989/20000<Z1 t := by dsimp [Z1]; nlinarith
  have hb : 0<9*Z1 t-2*Z0 t := by linarith
  have hm := mul_pos hp.1 hb
  dsimp only [rate]
  nlinarith

theorem inhibitor_rate {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    C*((1/2)*Z1 t/4-(1-(1/2))*Z0 t/2)<0 := by
  have h := filters_positive ht
  apply mul_neg_of_pos_of_neg hC
  linarith

end
end MindFormal.A595Carried.OmissionLeading
