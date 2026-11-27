import MindFormal.Tools.A617Judgment.EpisodeTrainingScale

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Filter A617Judgment.Episodes
open scoped Topology

/-- A common positive scale pays every member of a finite training
collection and the shared continuation noise. -/
theorem joint_training_scale {K : Type*} [Finite K]
    (C B price : K → ℝ) {dose Dq FW bx bw bq bwq q ε : ℝ}
    (hD : 0 < Dq) (hbx : 0 < bx) (hbw : 0 < bw)
    (hbq : 0 < bq) (hbwq : 0 < bwq) (hq : 0 < q) (hε : 0 < ε) (N : ℕ) :
    ∃ R : ℝ,1 < R ∧
      (∀ k,dose*C k*(2*B k/R^4+1/R) < ε ∧ price k/R^2 < q) ∧
      dose/R^4*Dq*FW < ε ∧
      2*N*Real.exp (-(bx^2/(2*(bx/R^3)^2*R^4)))+
        2*(N:ℝ)^2*Real.exp (-(bw^2/(2*(bw/R^3)^2*R^4)))+
        2*N*Real.exp (-(bq^2/(2*(bx/R^3)^2*Dq)))+
        2*(N:ℝ)^2*Real.exp (-(bwq^2/(2*(bw/R^3)^2*Dq))) < q := by
  have hcollection : ∀ᶠ R : ℝ in atTop,∀ k,
      dose*C k*(2*B k/R^4+1/R) < ε ∧ price k/R^2 < q := by
    apply Filter.eventually_all.mpr
    intro k
    have hp : Tendsto (fun R : ℝ ↦ price k/R^2) atTop (𝓝 0) := by
      simpa only [mul_zero,div_eq_mul_inv,mul_one,one_mul] using
        (tendsto_inverse_power 2 (by decide)).const_mul (price k)
    exact ((tendsto_training_occupation dose (C k) (B k)).eventually
      (gt_mem_nhds hε)).and (hp.eventually (gt_mem_nhds hq))
  have hx : 0 < bq^2/(2*bx^2*Dq) := by positivity
  have hw : 0 < bwq^2/(2*bw^2*Dq) := by positivity
  have hbase := tendsto_exp_power (by norm_num : (0:ℝ) < 1/2) 2 (by decide)
  have hprice : Tendsto (fun R : ℝ ↦
      2*N*Real.exp (-(1/2)*R^2)+2*(N:ℝ)^2*Real.exp (-(1/2)*R^2)+
        2*N*Real.exp (-(bq^2/(2*bx^2*Dq))*R^6)+
          2*(N:ℝ)^2*Real.exp (-(bwq^2/(2*bw^2*Dq))*R^6)) atTop (𝓝 0) := by
    have h1 := hbase.const_mul (2*(N:ℝ))
    have h2 := hbase.const_mul (2*(N:ℝ)^2)
    have h3 := (tendsto_exp_power hx 6 (by decide)).const_mul (2*(N:ℝ))
    have h4 := (tendsto_exp_power hw 6 (by decide)).const_mul (2*(N:ℝ)^2)
    simpa only [mul_zero,zero_add] using ((h1.add h2).add h3).add h4
  obtain ⟨R,hR,hc,hcont,hp⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (hcollection.and (((tendsto_training_continuation dose Dq FW).eventually
      (gt_mem_nhds hε)).and (hprice.eventually (gt_mem_nhds hq))))).exists
  have hR0 : 0 < R := lt_trans (by norm_num) hR
  refine ⟨R,hR,hc,hcont,?_⟩
  rw [scaled_excursion_training hbx hR0,scaled_excursion_training hbw hR0,
    scaled_excursion_query hbx hD hR0,scaled_excursion_query hbw hD hR0,
    show R^2/2=(1/2)*R^2 by ring]
  simpa only [neg_mul] using hp

end
end MindFormal.A695LogicPaper
