import MindFormal.Tools.A617Judgment.SupportBlockPaths
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory

theorem decay_integral_le {c T : ℝ} (hc : 0 < c) (_hT : 0 ≤ T) :
    (∫ t in 0..T,Real.exp (-c*t)) ≤ 1/c := by
  let F := fun t : ℝ ↦ -Real.exp (-c*t)/c
  have hd (t : ℝ) : HasDerivAt F (Real.exp (-c*t)) t := by
    convert ((((hasDerivAt_id t).const_mul (-c)).exp).neg.div_const c) using 1
    · funext a
      dsimp only [F,id_eq,Pi.neg_apply,Pi.mul_apply]
    · dsimp only [id_eq]
      field_simp [hc.ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-c*t))).intervalIntegrable
        0 T)
  rw [he]
  dsimp only [F]
  simp only [mul_zero,Real.exp_zero,neg_div,sub_neg_eq_add]
  have hh : 0 ≤ Real.exp (-c*T)/c := div_nonneg (Real.exp_pos _).le hc.le
  linarith

theorem time_decay_integral_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t in 0..T,t*Real.exp (-c*t)) ≤ 1/c^2 := by
  let F := fun t : ℝ ↦ -(t/c+1/c^2)*Real.exp (-c*t)
  have hd (t : ℝ) : HasDerivAt F (t*Real.exp (-c*t)) t := by
    have hp := (((hasDerivAt_id t).div_const c).add_const (1/c^2)).neg
    convert hp.mul (((hasDerivAt_id t).const_mul (-c)).exp) using 1
    · funext a
      dsimp only [F,id_eq,Pi.neg_apply,Pi.mul_apply]
    · dsimp only [id_eq,Pi.neg_apply,Pi.mul_apply]
      field_simp [hc.ne']
      all_goals ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) ((by fun_prop : Continuous (fun t : ℝ ↦ t*Real.exp
        (-c*t))).intervalIntegrable 0 T)
  rw [he]
  dsimp only [F]
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one]
  have hh : 0 ≤ (T/c+1/c^2)*Real.exp (-c*T) := by positivity
  linarith

theorem sq_time_decay_integral_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t in 0..T,t^2*Real.exp (-c*t)) ≤ 2/c^3 := by
  let F := fun t : ℝ ↦ -(t^2/c+2*t/c^2+2/c^3)*Real.exp (-c*t)
  have hd (t : ℝ) : HasDerivAt F (t^2*Real.exp (-c*t)) t := by
    have hp := ((((hasDerivAt_id t).pow 2).div_const c).add
      (((hasDerivAt_id t).const_mul 2).div_const (c^2))).add_const (2/c^3)
    convert hp.neg.mul (((hasDerivAt_id t).const_mul (-c)).exp) using 1
    · funext a
      dsimp only [F,id_eq,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    · dsimp only [id_eq,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
      norm_num only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
      field_simp [hc.ne']
      all_goals ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) ((by fun_prop : Continuous (fun t : ℝ ↦ t^2*Real.exp
        (-c*t))).intervalIntegrable 0 T)
  rw [he]
  dsimp only [F]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,zero_add,Real.exp_zero,mul_one]
  have hh : 0 ≤ (T^2/c+2*T/c^2+2/c^3)*Real.exp (-c*T) := by positivity
  linarith

/-- The finite-interval Cauchy--Schwarz step in S18. The positive bounds
are deterministic envelope integrals, not native path hypotheses. -/
theorem product_integral_le {T F G : ℝ} (hT : 0 ≤ T) (hF : 0 < F) (hG : 0 < G)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf2 : (∫ t in 0..T, (f t) ^ 2) ≤ F) (hg2 : (∫ t in 0..T, (g t) ^ 2) ≤ G) :
    (∫ t in 0..T,f t*g t) ≤ Real.sqrt (F*G) := by
  let p := Real.sqrt F
  let q := Real.sqrt G
  have hp : 0 < p := Real.sqrt_pos.mpr hF
  have hq : 0 < q := Real.sqrt_pos.mpr hG
  have hp2 : p^2=F := Real.sq_sqrt hF.le
  have hq2 : q^2=G := Real.sq_sqrt hG.le
  have hr : Real.sqrt (F*G)=p*q := Real.sqrt_mul hF.le G
  have hi : (∫ t in 0..T,(2*p*q)*(f t*g t)) ≤
      ∫ t in 0..T,G*(f t)^2+F*(g t)^2 := intervalIntegral.integral_mono_on hT
    ((by fun_prop : Continuous (fun t ↦ (2*p*q)*(f t*g t))).intervalIntegrable 0 T)
    ((by fun_prop : Continuous (fun t ↦ G*(f t)^2+F*(g t)^2)).intervalIntegrable 0 T)
    (fun t _ ↦ by nlinarith [sq_nonneg (q*f t-p*g t)])
  have hif : IntervalIntegrable (fun t ↦ G*(f t)^2) volume 0 T := by
    apply Continuous.intervalIntegrable; fun_prop
  have hig : IntervalIntegrable (fun t ↦ F*(g t)^2) volume 0 T := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hif hig,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  have h1 := mul_le_mul_of_nonneg_left hf2 hG.le
  have h2 := mul_le_mul_of_nonneg_left hg2 hF.le
  rw [hr]
  by_contra hn
  have hx : 0 < p*q*((∫ t in 0..T,f t*g t)-p*q) :=
    mul_pos (mul_pos hp hq) (sub_pos.mpr (not_le.mp hn))
  have hpq2 : (p*q)^2=F*G := by rw [mul_pow,hp2,hq2]
  nlinarith

end
end MindFormal.A617Judgment.SupportLearning
