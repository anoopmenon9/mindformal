import MindFormal.Example.A595Carried.ActiveThreshold
import MindFormal.Tools.A595Carried.Cohort

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The source uses one fixed cohort, common to every preparation. -/
def lo : ℝ := 1/4+(horizon:ℝ)/20
def hi : ℝ := 1/4+(horizon:ℝ)/4
def referenceAverage : ℝ := max 0 (min 1 ((referenceScore horizon-lo)/(hi-lo)))

theorem cohort_width : hi-lo=(horizon:ℝ)/5 := by unfold hi lo; ring

theorem cohort_order : lo<hi := by norm_num [lo,hi,horizon]

theorem reference_average_bounds :
    (gamma-363/100000-1/20)/(1/5)≤referenceAverage ∧
      referenceAverage≤(gamma+363/100000-1/20)/(1/5) := by
  have hs := reference_score_bounds (t:=(horizon:ℝ)) ⟨horizon.coe_nonneg,le_rfl⟩
  have hq : (gamma-363/100000-1/20)/(1/5)≤
      (referenceScore horizon-lo)/(hi-lo) ∧
      (referenceScore horizon-lo)/(hi-lo)≤(gamma+363/100000-1/20)/(1/5) := by
    norm_num [lo,hi,horizon] at hs ⊢
    constructor <;> linarith [hs.1,hs.2]
  have h0 : 0≤(referenceScore horizon-lo)/(hi-lo) := by
    have hn : (0:ℝ)≤(gamma-363/100000-1/20)/(1/5) := by norm_num [gamma]
    exact hn.trans hq.1
  have h1 : (referenceScore horizon-lo)/(hi-lo)≤1 := by
    have hn : (gamma+363/100000-1/20)/(1/5)≤(1:ℝ) := by norm_num [gamma]
    exact hq.2.trans hn
  simpa only [referenceAverage,min_eq_right h1,max_eq_right h0] using hq

/-- Decimal displays in the source are rounded. These rational bounds
retain the precision of the evaluated gamma expression. -/
theorem reference_average_decimal : 4008/10000<referenceAverage ∧ referenceAverage<4372/10000 := by
  have h := reference_average_bounds
  norm_num [gamma] at h
  constructor <;> linarith [h.1,h.2]

theorem certificate_price : scoreError/(hi-lo)+failure<401/100000 := by
  have he := exp_le_expUpper (y:=41/50000) (by norm_num) (by norm_num)
  have he' : Real.exp (820*(horizon:ℝ))≤1001/1000 := by
    have hr : (expUpper (41/50000):ℝ)≤1001/1000 := by
      norm_num [expUpper,Finset.sum_range_succ]
    have he'' : Real.exp (820*(horizon:ℝ))≤(expUpper (41/50000):ℝ) := by
      convert he using 1
      norm_num [horizon]
    exact he''.trans hr
  have hf : failure≤1/1000000000 := by
    have hl := Real.pow_div_factorial_le_exp (x:=(50:ℝ)) (by norm_num) 16
    have he : (36000000000:ℝ)≤Real.exp 50 := by norm_num at hl; linarith
    have hi : Real.exp (-50)≤(1/36000000000:ℝ) := by
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
    exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by norm_num)
  norm_num [scoreError,stateError,allowance,lo,hi,horizon] at he' ⊢
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

def cohortProbability : ℝ := (∫ ω in lo..hi,probability B hB ω)/(hi-lo)

/-- Actual probabilities come from native V and the original 18 noisy
coordinates. Each threshold has its own constructed certificate, and the
average uses the proved antitone measurable probability function. -/
theorem cohort_certificate : |cohortProbability B hB-referenceAverage|<401/100000 := by
  have h := cohort_band cohort_order
    (show 0≤ scoreError by unfold scoreError stateError allowance; positivity)
    (probability B hB) (probability_integrable B hB lo hi)
    (fun ω _ ↦ (probability_band B hB ω).1)
    (fun ω _ ↦ (probability_band B hB ω).2)
  exact h.trans_lt certificate_price

end
end MindFormal.A595Carried.Active
