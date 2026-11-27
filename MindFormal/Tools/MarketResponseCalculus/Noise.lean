import MindFormal.Tools.MarketComparisonMath.Variance
import Mathlib
set_option linter.style.header false

/-! Two displayed conditional controls, with their actual normalization and CDF. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open MindFormal.MarketComparisonMath

def twoMass (h : ℝ) (high : Bool) : ℝ := if high then h else 1 - h
def twoPrice (low high : ℝ) (upper : Bool) : ℝ := if upper then high else low

theorem two_mass_total (h : ℝ) : (∑ i, twoMass h i) = 1 := by
  simp [twoMass]

theorem two_mass_probability (h : ℝ) : acceptedProbability (twoMass h) = twoMass h := by
  funext i
  simp only [acceptedProbability, two_mass_total, div_one]

theorem two_mass_nonnegative {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    ∀ i, 0 ≤ twoMass h i := by
  intro i
  cases i <;> simp [twoMass] <;> linarith [hh.1, hh.2]

theorem two_price_variance (low high h : ℝ) :
    priceVariance (acceptedProbability (twoMass h)) (twoPrice low high) =
      (high - low) ^ 2 * h * (1 - h) := by
  rw [variance_pair_identity _ _ (accepted_normalization _ (by rw [two_mass_total]; norm_num))]
  simp [two_mass_probability, twoMass, twoPrice]
  ring

theorem two_price_variance_derivative (low high h : ℝ) :
    HasDerivAt (fun y ↦ priceVariance (acceptedProbability (twoMass y)) (twoPrice low high))
      ((high - low) ^ 2 * (1 - 2 * h)) h := by
  have hd := ((hasDerivAt_id h).mul ((hasDerivAt_const h (1 : ℝ)).sub (hasDerivAt_id h))).const_mul
    ((high - low) ^ 2)
  convert hd using 1
  · funext y
    simpa only [Pi.mul_apply, Pi.sub_apply, id_eq, mul_assoc] using two_price_variance low high y
  · simp only [Pi.sub_apply, id_eq]
    ring

def standardCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem standardCDF_integral (x : ℝ) :
    standardCDF x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  rw [standardCDF, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))

theorem standardCDF_derivative (x : ℝ) :
    HasDerivAt standardCDF (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hi := integrable_gaussianPDFReal 0 1
  have heq : standardCDF = fun y ↦ standardCDF 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z := by
    funext y
    rw [standardCDF_integral y, standardCDF_integral 0]
    have h := intervalIntegral.integral_Iic_sub_Iic
      (hi.integrableOn (s := Iic (0 : ℝ))) (hi.integrableOn (s := Iic y))
    linarith
  have hd : HasDerivAt (fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z)
      (gaussianPDFReal 0 1 x) x := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh : HasDerivAt (fun y ↦ standardCDF 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z)
      (gaussianPDFReal 0 1 x) x := by
    simpa only [zero_add] using (hasDerivAt_const x (standardCDF 0)).fun_add hd
  exact heq.symm ▸ hh

def cutoffAcceptance (cutoff price scale : ℝ) : ℝ := standardCDF ((cutoff - price) / scale)

theorem cutoff_derivative (cutoff price scale : ℝ) (hs : 0 < scale) :
    HasDerivAt (fun s ↦ cutoffAcceptance cutoff price s)
      (-(cutoff - price) * gaussianPDFReal 0 1 ((cutoff - price) / scale) / scale ^ 2) scale := by
  have hd := (hasDerivAt_const scale (cutoff - price)).div (hasDerivAt_id scale) hs.ne'
  convert (standardCDF_derivative ((cutoff - price) / scale)).comp scale hd using 1
  · rfl
  · simp only [id_eq]
    ring

theorem cutoff_signs (cutoff price scale : ℝ) (hs : 0 < scale) :
    let d := -(cutoff - price) * gaussianPDFReal 0 1 ((cutoff - price) / scale) / scale ^ 2
    (d < 0 ↔ price < cutoff) ∧ (d = 0 ↔ price = cutoff) ∧ (0 < d ↔ cutoff < price) := by
  have hp := gaussianPDFReal_pos 0 (1 : ℝ≥0) ((cutoff - price) / scale) (by norm_num)
  have hsq : 0 < scale ^ 2 := sq_pos_of_pos hs
  dsimp only
  have hc : 0 < gaussianPDFReal 0 1 ((cutoff - price) / scale) / scale ^ 2 := div_pos hp hsq
  have heq : -(cutoff - price) * gaussianPDFReal 0 1 ((cutoff - price) / scale) / scale ^ 2 =
      (price - cutoff) * (gaussianPDFReal 0 1 ((cutoff - price) / scale) / scale ^ 2) := by ring
  rw [heq]
  constructor
  · constructor
    · intro h
      by_contra hn
      have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) hc.le
      linarith
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hc
  constructor
  · rw [mul_eq_zero, or_iff_left hc.ne', sub_eq_zero]
  · rw [mul_pos_iff_of_pos_right hc, sub_pos]

end
end MindFormal.MarketResponseCalculus
