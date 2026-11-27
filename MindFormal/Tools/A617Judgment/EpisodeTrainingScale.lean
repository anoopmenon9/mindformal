import Mathlib
set_option linter.style.header false

/-! Finite N3/N5 training-time choices at fixed dose. T=R^4,
z=R^3 and strictly positive activity/relation amplitudes proportional
to R^-3 pay the occupation and both continuation-noise bills. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Filter
open scoped Topology

theorem tendsto_inverse_power (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun R : ℝ ↦ 1/R^n) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn : Tendsto (fun R : ℝ ↦ R^n) atTop atTop))

theorem tendsto_training_occupation (dose C B : ℝ) :
    Tendsto (fun R : ℝ ↦ dose*C*(2*B/R^4+1/R)) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_add,pow_one,div_eq_mul_inv,mul_one,one_mul] using
    (((tendsto_inverse_power 4 (by decide)).const_mul (2*B)).add
      (tendsto_inverse_power 1 (by decide))).const_mul (dose*C)

theorem tendsto_training_continuation (dose Dq FW : ℝ) :
    Tendsto (fun R : ℝ ↦ dose/R^4*Dq*FW) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_one,one_mul,mul_zero,zero_mul] using
    (((tendsto_inverse_power 4 (by decide)).const_mul dose).mul_const Dq).mul_const FW

theorem tendsto_exp_power {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun R : ℝ ↦ Real.exp (-a*R^n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun R : ℝ ↦ a*R^n) atTop atTop :=
    (tendsto_pow_atTop hn).const_mul_atTop ha
  simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hh

theorem scaled_excursion_training {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    b^2/(2*(b/R^3)^2*R^4) = R^2/2 := by
  field_simp

theorem scaled_excursion_query {b bq Dq R : ℝ}
    (hb : 0 < b) (hD : 0 < Dq) (hR : 0 < R) :
    bq^2/(2*(b/R^3)^2*Dq) = (bq^2/(2*b^2*Dq))*R^6 := by
  field_simp

theorem finite_training_scale {dose C B Dq FW K bx bw bq bwq q ε : ℝ}
    (hdose : 0 < dose) (hD : 0 < Dq) (hbx : 0 < bx) (hbw : 0 < bw)
    (hbq : 0 < bq) (hbwq : 0 < bwq) (hq : 0 < q) (hε : 0 < ε) (N : ℕ) :
    ∃ R : ℝ, 1 < R ∧ 0 < dose/R^4 ∧ 0 < bx/R^3 ∧ 0 < bw/R^3 ∧
      dose*C*(2*B/R^4+1/R) < ε ∧ dose/R^4*Dq*FW < ε ∧ K/R^2 < q ∧
      2*N*Real.exp (-(bx^2/(2*(bx/R^3)^2*R^4)))+
        2*(N : ℝ)^2*Real.exp (-(bw^2/(2*(bw/R^3)^2*R^4)))+
        2*N*Real.exp (-(bq^2/(2*(bx/R^3)^2*Dq)))+
        2*(N : ℝ)^2*Real.exp (-(bwq^2/(2*(bw/R^3)^2*Dq))) < q := by
  have hK : Tendsto (fun R : ℝ ↦ K/R^2) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv,mul_one,one_mul] using
      (tendsto_inverse_power 2 (by decide)).const_mul K
  have hx : 0 < bq^2/(2*bx^2*Dq) := by positivity
  have hw : 0 < bwq^2/(2*bw^2*Dq) := by positivity
  have hbase := tendsto_exp_power (by norm_num : (0 : ℝ) < 1/2) 2 (by decide)
  have hprice : Tendsto (fun R : ℝ ↦
      2*N*Real.exp (-(1/2)*R^2)+2*(N : ℝ)^2*Real.exp (-(1/2)*R^2)+
        2*N*Real.exp (-(bq^2/(2*bx^2*Dq))*R^6)+
          2*(N : ℝ)^2*Real.exp (-(bwq^2/(2*bw^2*Dq))*R^6)) atTop (𝓝 0) := by
    have ht1 := hbase.const_mul (2*(N : ℝ))
    have ht2 := hbase.const_mul (2*(N : ℝ)^2)
    have ht3 := (tendsto_exp_power hx 6 (by decide)).const_mul (2*(N : ℝ))
    have ht4 := (tendsto_exp_power hw 6 (by decide)).const_mul (2*(N : ℝ)^2)
    simpa only [mul_zero,zero_add] using ((ht1.add ht2).add ht3).add ht4
  obtain ⟨R,hR,hocc,hcont,hk,hp⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and
      (((tendsto_training_occupation dose C B).eventually (gt_mem_nhds hε)).and
        (((tendsto_training_continuation dose Dq FW).eventually (gt_mem_nhds hε)).and
          ((hK.eventually (gt_mem_nhds hq)).and
            (hprice.eventually (gt_mem_nhds hq)))))).exists
  have hR0 : 0 < R := lt_trans (by norm_num) hR
  refine ⟨R,hR,by positivity,by positivity,by positivity,hocc,hcont,hk,?_⟩
  rw [scaled_excursion_training hbx hR0,scaled_excursion_training hbw hR0,
    scaled_excursion_query hbx hD hR0,scaled_excursion_query hbw hD hR0]
  rw [show R^2/2 = (1/2)*R^2 by ring]
  simpa only [neg_mul] using hp

end
end MindFormal.A617Judgment.Episodes
