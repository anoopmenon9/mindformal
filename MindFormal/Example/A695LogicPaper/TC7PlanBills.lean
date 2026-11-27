import MindFormal.Example.A695LogicPaper.TC7Plan

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- The uniform quiet-link budget dominates the full occupation bill
for either examination arm's actual instruction duration. -/
theorem quiet_bill_paid {ε : ℝ} (P : FiniteReadPlan ε) {t K : ℝ}
    (ht : t∈Icc (0 : ℝ) (11/10)) (hK : K ≤ 3) :
    (writeGain : ℝ)*((focusDrive : ℝ)+86)*
        (2/(P.ν : ℝ)+2/(P.lam : ℝ)+4*P.b*t)+
      ((writeGain : ℝ)*K/2)*(2/(P.ν : ℝ)+4*P.b*t)+4*P.b ≤ readStep := by
  have hm : 0<(writeGain : ℝ) := by norm_num [writeGain]
  have hd : 0 ≤ (focusDrive : ℝ) := by norm_num [focusDrive]
  have hν : 0<(P.ν : ℝ) := Rat.cast_pos.mpr P.hν
  have hlam : 0<(P.lam : ℝ) := Rat.cast_pos.mpr P.hlam
  have hb := P.b_pos.le
  have htime : 4*P.b*t ≤ (22/5)*P.b := by nlinarith [ht.2]
  have hKcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK hm.le)
    (by positivity [ht.1] : 0 ≤ 2/(P.ν : ℝ)+4*P.b*t)
  have hnoisecost := mul_le_mul_of_nonneg_left htime
    (show 0 ≤ (writeGain : ℝ)*((focusDrive : ℝ)+86)+3*(writeGain : ℝ)/2 by positivity)
  have hrelax : 0 ≤ (3*(writeGain : ℝ)/2)*(2/(P.lam : ℝ)) := by positivity
  have hpaid := P.quiet_paid
  dsimp only [quietClock,quietNoise,quietFactor] at hpaid
  simp only [div_eq_mul_inv] at hpaid hKcost hnoisecost hrelax ⊢
  nlinarith

/-- The instruction receiver's large raw drive pays the source tail.
The remaining long-window loss uses its bounded entering coefficient. -/
theorem auxiliary_bill_paid {ε : ℝ} (P : FiniteReadPlan ε) {t : ℝ}
    (hε : 0<ε) (ht : t∈Icc (0 : ℝ) (11/10)) :
    (writeGain : ℝ)*(instructionLoad ε+(focusDrive : ℝ)+12*instructionRowCap ε+2)*
        (2/(P.ν : ℝ)+2/(P.lam : ℝ)+4*P.b*t)+
      3*(writeGain : ℝ)*t+4*P.b ≤ 1/1000 := by
  have hm : 0<(writeGain : ℝ) := by norm_num [writeGain]
  have hA := (plan_coefficients_nonneg hε).2.2.1
  have hb := P.b_pos.le
  have htime : 4*P.b*t ≤ (22/5)*P.b := by nlinarith [ht.2]
  have hnoisecost := mul_le_mul_of_nonneg_left htime hA.le
  have hlong : 3*(writeGain : ℝ)*t ≤ (33/10)*(writeGain : ℝ) := by
    nlinarith [ht.2]
  have hpaid := P.auxiliary_paid
  dsimp only [auxiliaryNoise] at hpaid
  dsimp only [auxiliaryFactor] at hpaid hnoisecost
  simp only [div_eq_mul_inv] at hpaid hnoisecost ⊢
  nlinarith

end
end MindFormal.A695LogicPaper.TC7
