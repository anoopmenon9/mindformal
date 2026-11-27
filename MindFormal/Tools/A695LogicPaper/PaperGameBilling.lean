import MindFormal.Tools.A695LogicPaper.PaymentCoupling

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- CRG.5 pays both complete participant-error events. The bounded
scores include missing, malformed and late outcomes. -/
theorem gross_comparison (actual1 actual0 ideal1 ideal0 : Ω → ℝ)
    (ha1 : Integrable actual1 μ) (ha0 : Integrable actual0 μ)
    (hi1 : Integrable ideal1 μ) (hi0 : Integrable ideal0 μ)
    (bad1 bad0 : Set Ω) (hm1 : MeasurableSet bad1) (hm0 : MeasurableSet bad0)
    (R1 R0 ε1 ε0 Δ : ℝ) (hR1 : 0 ≤ R1) (hR0 : 0 ≤ R0)
    (hr1 : ∀ ω,ideal1 ω-actual1 ω ≤ R1) (hr0 : ∀ ω,actual0 ω-ideal0 ω ≤ R0)
    (he1 : ∀ ω,ω∉bad1 → actual1 ω=ideal1 ω)
    (he0 : ∀ ω,ω∉bad0 → actual0 ω=ideal0 ω)
    (hp1 : μ.real bad1 ≤ ε1) (hp0 : μ.real bad0 ≤ ε0)
    (hΔ : Δ ≤ (∫ ω,ideal1 ω ∂μ)-(∫ ω,ideal0 ω ∂μ)) :
    Δ-R1*ε1-R0*ε0 ≤ (∫ ω,actual1 ω ∂μ)-(∫ ω,actual0 ω ∂μ) := by
  have h1 := SecurityProgram.coupled_payment_integral μ actual1 ideal1 ha1 hi1
    bad1 univ hm1 R1 hr1 he1
  have h0 := SecurityProgram.coupled_payment_integral μ (-actual0) (-ideal0) ha0.neg hi0.neg
    bad0 univ hm0 R0 (by intro ω; simpa only [Pi.neg_apply,neg_sub_neg] using hr0 ω)
    (by intro ω hω; exact congrArg Neg.neg (he0 ω hω))
  simp only [setIntegral_univ,univ_inter,Pi.neg_apply] at h1 h0
  rw [integral_neg,integral_neg] at h0
  have hprice1 := mul_le_mul_of_nonneg_left hp1 hR1
  have hprice0 := mul_le_mul_of_nonneg_left hp0 hR0
  linarith

omit [IsProbabilityMeasure μ] in
/-- CRG.6 retains both actual horizons and every additional fee,
acquisition/diagnostic and payoff-baseline term in the declared instrument. -/
theorem total_comparison (gross1 gross0 loss1 loss0 extra1 extra0 : Ω → ℝ)
    (hg1 : Integrable gross1 μ) (hg0 : Integrable gross0 μ)
    (hl1 : Integrable loss1 μ) (hl0 : Integrable loss0 μ)
    (hx1 : Integrable extra1 μ) (hx0 : Integrable extra0 μ)
    (Λ bracket H1 H0 Bfee Blearn : ℝ) (hΛ : 0<Λ)
    (hg : bracket ≤ (∫ ω,gross1 ω ∂μ)-(∫ ω,gross0 ω ∂μ))
    (hc : (∫ ω,loss1 ω ∂μ)-(∫ ω,loss0 ω ∂μ) ≤ (9/4)*(H1+H0))
    (hx : (∫ ω,extra1 ω ∂μ)-(∫ ω,extra0 ω ∂μ) ≤ Bfee+Blearn) :
    Λ*bracket-(9/4)*(H1+H0)-Bfee-Blearn ≤
      (∫ ω,Λ*gross1 ω-loss1 ω-extra1 ω ∂μ)-
        (∫ ω,Λ*gross0 ω-loss0 ω-extra0 ω ∂μ) := by
  have ht1 := integral_sub ((hg1.const_mul Λ).sub hl1) hx1
  have ht0 := integral_sub ((hg0.const_mul Λ).sub hl0) hx0
  simp only [Pi.sub_apply] at ht1 ht0
  rw [integral_sub (hg1.const_mul Λ) hl1,integral_const_mul] at ht1
  rw [integral_sub (hg0.const_mul Λ) hl0,integral_const_mul] at ht0
  rw [ht1,ht0]
  have hm := mul_le_mul_of_nonneg_left hg hΛ.le
  linarith

theorem scaled_positive {bracket cost : ℝ} (h : 0<bracket) :
    ∃ Λ : ℝ,0<Λ ∧ cost<Λ*bracket := by
  refine ⟨(max cost 0+1)/bracket,div_pos (by positivity) h,?_⟩
  rw [div_mul_cancel₀ _ h.ne']
  linarith [le_max_left cost 0]

theorem new_error_examples :
    (2800/81 : ℝ)-1225*(1/1000)-1225*(1/1000)=52031/1620 ∧
    (32.11 : ℝ)<52031/1620 ∧
    (1 : ℝ)-6*(1/1000)-6*(1/1000)=988/1000 ∧ (0 : ℝ)<988/1000 := by
  norm_num

/-- An unchanged exposed record cannot reveal which unseen continuation
was used. This formulation permits an actual noisy exposure probability. -/
theorem unexposed_forecast_obstruction (error0 error1 exposure : Set Ω)
    (hm : MeasurableSet exposure) (d : ℝ) (hp : μ.real exposure ≤ d)
    (hc : exposureᶜ ⊆ error0 ∪ error1) :
    1-d ≤ μ.real error0+μ.real error1 := by
  have hsub := (measureReal_mono (μ:=μ) hc).trans (measureReal_union_le error0 error1)
  rw [probReal_compl_eq_one_sub hm] at hsub
  linarith

end
end MindFormal.A695LogicPaper.PaperGames
