import MindFormal.Tools.RetellingSeparation.NoisyComparison

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory RetellingSeparation

theorem full_writer_corridor {F A w rate level eF eA W : ℝ}
    (hF : |F-rate*level| ≤ eF) (hA : |A-rate| ≤ eA) (hw : |w| ≤ W) :
    |F-A*w-rate*(level-w)| ≤ eF+eA*W := by
  have heA : 0 ≤ eA := (abs_nonneg _).trans hA
  calc
    _ = |(F-rate*level)-(A-rate)*w| := by congr 1; ring
    _ ≤ |F-rate*level|+|(A-rate)*w| := abs_sub _ _
    _ ≤ eF+eA*W := by
      rw [abs_mul]
      exact add_le_add hF (mul_le_mul hA hw (abs_nonneg _) heA)

/-- S2--S3 on the signed complete writer. Both writers are inside D;
the original accumulated innovation is bounded, never differentiated. -/
theorem full_route_bound {T rate level start e b : ℝ} (hT : 0 ≤ T)
    (hr : 0 < rate) (_he : 0 ≤ e) (w D ξ : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 T)) (hD : IntervalIntegrable D volume 0 T)
    (hξ : ∀ u ∈ Icc 0 T, |ξ u| ≤ b)
    (hinc : ∀ u ∈ Icc 0 T, w T-w u=(∫ z in u..T,D z)+(ξ T-ξ u))
    (hcorridor : ∀ u ∈ Icc 0 T, |D u-rate*(level-w u)| ≤ e) :
    |w T-relaxation rate level start T| ≤
      |w 0-start| * Real.exp (-rate*T)+e/rate*(1-Real.exp (-rate*T))+2*b := by
  let d := |w 0-start|
  let upper := relaxation rate (level+e/rate) (start+d)
  let lower := relaxation rate (level-e/rate) (start-d)
  have hup := noisy_comparison_upper hT w D ξ upper
    (fun u ↦ rate*(level+e/rate-upper u)) hw hD
    (relaxation_deriv rate _ _) ((by unfold upper relaxation; fun_prop :
      Continuous (fun u : ℝ ↦ rate*(level+e/rate-upper u))).intervalIntegrable _ _)
    hξ hinc (by
      simp only [upper,relaxation,mul_zero,Real.exp_zero,mul_one]
      linarith [le_abs_self (w 0-start)]) (by
      intro u hu hwu
      have h := (abs_le.mp (hcorridor u hu)).2
      have heq : rate*(e/rate)=e := mul_div_cancel₀ e hr.ne'
      nlinarith)
  have hlo := noisy_comparison_lower hT w D ξ lower
    (fun u ↦ rate*(level-e/rate-lower u)) hw hD
    (relaxation_deriv rate _ _) ((by unfold lower relaxation; fun_prop :
      Continuous (fun u : ℝ ↦ rate*(level-e/rate-lower u))).intervalIntegrable _ _)
    hξ hinc (by
      simp only [lower,relaxation,mul_zero,Real.exp_zero,mul_one]
      linarith [neg_le_abs (w 0-start)]) (by
      intro u hu hwu
      have h := (abs_le.mp (hcorridor u hu)).1
      have heq : rate*(e/rate)=e := mul_div_cancel₀ e hr.ne'
      nlinarith)
  apply abs_le.mpr
  dsimp only [upper,lower,relaxation,d] at hup hlo ⊢
  constructor <;> nlinarith

def sourceContrast (Z KS KI DS DI aS aI T : ℝ) : ℝ :=
  Z+KS*DS*(1-Real.exp (-aS*T))-KI*DI*(1-Real.exp (-aI*T))

theorem sourceContrast_deriv (Z KS KI DS DI aS aI T : ℝ) :
    HasDerivAt (sourceContrast Z KS KI DS DI aS aI)
      (KS*aS*DS*Real.exp (-aS*T)-KI*aI*DI*Real.exp (-aI*T)) T := by
  convert (((((hasDerivAt_id T).const_mul (-aS)).exp).const_sub 1).const_mul
    (KS*DS)).const_add Z |>.sub
    (((((hasDerivAt_id T).const_mul (-aI)).exp).const_sub 1).const_mul (KI*DI)) using 1
  · rfl
  · simp only [id_eq]
    ring

/-- A sign test valid also at equal rates, zero exposure and nonpositive
turning exposures. It avoids an implicit positive-turn assumption. -/
theorem source_rate_sign {AS AI aS aI T : ℝ} (hS : 0 < AS) (hI : 0 < AI) :
    (0 < AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T) ↔
      (aS-aI)*T < Real.log (AS/AI)) ∧
    (AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)=0 ↔
      (aS-aI)*T=Real.log (AS/AI)) ∧
    (AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T) < 0 ↔
      Real.log (AS/AI) < (aS-aI)*T) := by
  have hs : AS*Real.exp (-aS*T)=Real.exp (Real.log AS-aS*T) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hS]
    simp only [neg_mul]
  have hi : AI*Real.exp (-aI*T)=Real.exp (Real.log AI-aI*T) := by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hI]
    simp only [neg_mul]
  rw [hs,hi,sub_pos,sub_eq_zero,sub_neg,Real.exp_lt_exp,Real.exp_injective.eq_iff,
    Real.exp_lt_exp,Real.log_div hS.ne' hI.ne']
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

theorem source_turn {AS AI aS aI : ℝ} (hS : 0 < AS) (hI : 0 < AI)
    (hne : aS≠aI) :
    let turn := Real.log (AS/AI)/(aS-aI)
    (∀ T, AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)=0 ↔ T=turn) ∧
    (0 < turn ↔ (AI < AS ∧ aI < aS) ∨ (AS < AI ∧ aS < aI)) := by
  intro turn
  have hc : aS-aI≠0 := sub_ne_zero.mpr hne
  constructor
  · intro T
    rw [(source_rate_sign (T := T) hS hI).2.1]
    dsimp only [turn]
    constructor
    · intro h
      apply (eq_div_iff hc).mpr
      linarith
    · intro h
      rw [h,mul_div_cancel₀ _ hc]
  · have hp : 0 < Real.log (AS/AI) ↔ AI < AS := by
      rw [Real.log_div hS.ne' hI.ne',sub_pos,Real.log_lt_log_iff hI hS]
    have hn : Real.log (AS/AI) < 0 ↔ AS < AI := by
      rw [Real.log_div hS.ne' hI.ne',sub_neg,Real.log_lt_log_iff hS hI]
    simp only [turn,div_pos_iff,hp,hn,sub_pos,sub_neg]

theorem source_strength_deriv {KS KI T z : ℝ}
    {Z DS DI aS aI : ℝ → ℝ} {dZ dDS dDI daS daI : ℝ}
    (hZ : HasDerivAt Z dZ z) (hDS : HasDerivAt DS dDS z)
    (hDI : HasDerivAt DI dDI z) (haS : HasDerivAt aS daS z)
    (haI : HasDerivAt aI daI z) :
    HasDerivAt (fun z ↦ sourceContrast (Z z) KS KI (DS z) (DI z) (aS z) (aI z) T)
      (dZ+KS*(dDS*(1-Real.exp (-aS z*T))+DS z*T*daS*Real.exp (-aS z*T))-
        KI*(dDI*(1-Real.exp (-aI z*T))+DI z*T*daI*Real.exp (-aI z*T))) z := by
  convert hZ.add ((hDS.mul (((haS.neg.mul_const T).exp).const_sub 1)).const_mul KS) |>.sub
    ((hDI.mul (((haI.neg.mul_const T).exp).const_sub 1)).const_mul KI) using 1
  · ext u
    simp only [sourceContrast,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
    ring
  · simp only [Pi.neg_apply]
    ring

end
end MindFormal.A617Transaction
