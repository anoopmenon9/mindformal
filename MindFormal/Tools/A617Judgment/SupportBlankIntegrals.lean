import MindFormal.Tools.A617Judgment.SupportEnvelopeIntegrals
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory

def blankX1 (X γ e H : ℝ) : ℝ := X/γ+e*H
def blankX2 (X γ e H : ℝ) : ℝ := X^2/γ+2*e^2*H
def blankR2 (X lr c e H : ℝ) : ℝ := X^2*(1/c+lr/c^2+lr^2/(2*c^3))+2*e^2*H

/-- The three S18 integral budgets hold at every prefix of the blank. -/
theorem blank_integral_budgets {X γ lr c e H t : ℝ}
    (hX : 0 < X) (hγ : 0 < γ) (hlr : 0 ≤ lr) (hc : 0 < c) (he : 0 ≤ e)
    (ht : t ∈ Icc 0 H) :
    (∫ s in 0..t,blankXEnvelope X γ e s) ≤ blankX1 X γ e H ∧
    (∫ s in 0..t,(blankREnvelope X lr c e s)^2) ≤ blankR2 X lr c e H ∧
    (∫ s in 0..t,blankXEnvelope X γ e s*blankREnvelope X lr c e s) ≤
      Real.sqrt (blankR2 X lr c e H*blankX2 X γ e H) := by
  have hH : 0 ≤ H := ht.1.trans ht.2
  have hx2 : (∫ s in 0..t,(blankXEnvelope X γ e s)^2) ≤ blankX2 X γ e H :=
    (blankX_sq_integral_le hγ ht.1).trans (by
      have hh := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*e^2)
      unfold blankX2
      linarith)
  have hr2 : (∫ s in 0..t,(blankREnvelope X lr c e s)^2) ≤ blankR2 X lr c e H :=
    (blankR_sq_integral_le hlr hc ht.1).trans (by
      have hh := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*e^2)
      unfold blankR2
      linarith)
  have hxp : 0 < blankX2 X γ e H := by unfold blankX2; positivity
  have hrp : 0 < blankR2 X lr c e H := by unfold blankR2; positivity
  have hprod := product_integral_le ht.1 hxp hrp
    (blankXEnvelope X γ e) (blankREnvelope X lr c e)
    (by unfold blankXEnvelope; fun_prop) (by unfold blankREnvelope; fun_prop) hx2 hr2
  rw [mul_comm (blankX2 X γ e H) (blankR2 X lr c e H)] at hprod
  refine ⟨(blankX_integral_le hX.le hγ ht.1).trans ?_,hr2,hprod⟩
  have hh := mul_le_mul_of_nonneg_left ht.2 he
  unfold blankX1
  linarith

end
end MindFormal.A617Judgment.SupportLearning
