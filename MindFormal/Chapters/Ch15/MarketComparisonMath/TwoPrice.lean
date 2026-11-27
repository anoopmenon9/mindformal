import MindFormal.Tools.MarketComparisonMath.Variance
import Mathlib.Analysis.Calculus.Deriv.Add
set_option linter.style.header false

/-! # IM2.3's fixed-opportunity strict-cutoff reference

The two prices and two buyer cutoffs are the printed reference instrument.
Every sampled opportunity is feasible; buyer sampling and the equal price
weights are fixed. These are conditional reference data, not a construction
of learned native cutoffs or an infinite-time occupation certificate.
-/

namespace MindFormal.MarketComparisonMath
noncomputable section
open scoped BigOperators

def offeredPrice (high : Bool) : ℝ := if high then 3 else 1

def buyerCutoff (high : Bool) : ℝ := if high then 4 else 2

def buyerWeight (theta : ℝ) (high : Bool) : ℝ := if high then theta else 1 - theta

/-- Equal price opportunities, independently sampled buyer types, and the
noise-free strict seller/buyer comparisons on the feasible opportunities. -/
def twoPriceMass (feasible : Bool → Bool → Prop) [DecidableRel feasible]
    (seller theta : ℝ) (price : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ buyer : Bool, buyerWeight theta buyer *
    if feasible price buyer ∧ seller < offeredPrice price ∧
      offeredPrice price < buyerCutoff buyer then 1 else 0

variable (feasible : Bool → Bool → Prop) [DecidableRel feasible]
    (hfeasible : ∀ price buyer, feasible price buyer) (seller : ℝ) (hs : seller < 1)

include hfeasible hs

theorem two_price_masses (theta : ℝ) :
    twoPriceMass feasible seller theta false = 1 / 2 ∧
      twoPriceMass feasible seller theta true = theta / 2 := by
  have hs3 : seller < 3 := by linarith
  constructor
  · norm_num [twoPriceMass,Fintype.sum_bool,buyerWeight,offeredPrice,buyerCutoff,
      hfeasible,hs]
  · norm_num [twoPriceMass,Fintype.sum_bool,buyerWeight,offeredPrice,buyerCutoff,
      hfeasible,hs3]
    ring

theorem two_price_total (theta : ℝ) :
    (∑ q, twoPriceMass feasible seller theta q) = (1 + theta) / 2 := by
  obtain ⟨hl,hh⟩ := two_price_masses feasible hfeasible seller hs theta
  simp only [Fintype.sum_bool,hh,hl]
  ring

theorem two_price_probabilities (theta : ℝ) :
    acceptedProbability (twoPriceMass feasible seller theta) false = 1 / (1 + theta) ∧
      acceptedProbability (twoPriceMass feasible seller theta) true = theta / (1 + theta) := by
  obtain ⟨hl,hh⟩ := two_price_masses feasible hfeasible seller hs theta
  simp only [acceptedProbability,two_price_total feasible hfeasible seller hs,hl,hh]
  by_cases hden : 1 + theta = 0
  · simp [hden]
  · constructor <;> field_simp

theorem two_price_mean (theta : ℝ) (hden : 1 + theta ≠ 0) :
    priceMean (acceptedProbability (twoPriceMass feasible seller theta)) offeredPrice =
      1 + 2 * theta / (1 + theta) := by
  obtain ⟨hl,hh⟩ := two_price_probabilities feasible hfeasible seller hs theta
  simp only [priceMean,Fintype.sum_bool,hl,hh]
  norm_num [offeredPrice]
  field_simp
  ring

/-- The algebraic extension is also defined at -1 by real division by zero.
Only theta in [0,1] is interpreted as a buyer mixture. -/
theorem two_price_variance (theta : ℝ) :
    priceVariance (acceptedProbability (twoPriceMass feasible seller theta)) offeredPrice =
      4 * theta / (1 + theta) ^ 2 := by
  obtain ⟨hl,hh⟩ := two_price_probabilities feasible hfeasible seller hs theta
  by_cases hden : 1 + theta = 0
  · simp [priceVariance,hl,hh,hden]
  · have hmean := two_price_mean feasible hfeasible seller hs theta hden
    simp only [priceVariance,Fintype.sum_bool,hl,hh,hmean]
    norm_num [offeredPrice]
    field_simp
    ring

theorem two_price_variance_derivative (theta : ℝ) (htheta : 0 ≤ theta) :
    HasDerivAt
      (fun t ↦ priceVariance (acceptedProbability (twoPriceMass feasible seller t))
        offeredPrice)
      (4 * (1 - theta) / (1 + theta) ^ 3) theta := by
  have hden : 1 + theta ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 theta := by
    simpa using (hasDerivAt_id theta).const_mul (4 : ℝ)
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 theta := by
    apply (hasDerivAt_const_add_iff (1 : ℝ)).2
    exact hasDerivAt_id' theta
  have hd := hnum.fun_div (hbase.pow 2) (pow_ne_zero 2 hden)
  have heq : (fun t ↦ priceVariance
      (acceptedProbability (twoPriceMass feasible seller t)) offeredPrice) =
      (fun t ↦ 4 * t / (1 + t) ^ 2) :=
    funext (two_price_variance feasible hfeasible seller hs)
  rw [heq]
  convert hd using 1
  norm_num
  field_simp
  ring

theorem two_price_endpoints :
    acceptedProbability (twoPriceMass feasible seller 0) false = 1 ∧
      acceptedProbability (twoPriceMass feasible seller 0) true = 0 ∧
      priceVariance (acceptedProbability (twoPriceMass feasible seller 0)) offeredPrice = 0 ∧
      acceptedProbability (twoPriceMass feasible seller 1) false = 1 / 2 ∧
      acceptedProbability (twoPriceMass feasible seller 1) true = 1 / 2 ∧
      priceVariance (acceptedProbability (twoPriceMass feasible seller 1)) offeredPrice = 1 := by
  have hp0 := two_price_probabilities feasible hfeasible seller hs 0
  have hp1 := two_price_probabilities feasible hfeasible seller hs 1
  have hv0 := two_price_variance feasible hfeasible seller hs 0
  have hv1 := two_price_variance feasible hfeasible seller hs 1
  norm_num at hp0 hp1 hv0 hv1
  exact ⟨hp0.1,hp0.2,hv0,hp1.1,hp1.2,hv1⟩

structure TwoPriceConsequences (feasible : Bool → Bool → Prop) [DecidableRel feasible]
    (seller theta : ℝ) : Prop where
  mass_low : twoPriceMass feasible seller theta false = 1 / 2
  mass_high : twoPriceMass feasible seller theta true = theta / 2
  total : (∑ q, twoPriceMass feasible seller theta q) = (1 + theta) / 2
  total_positive : 0 < ∑ q, twoPriceMass feasible seller theta q
  mass_nonnegative : ∀ q, 0 ≤ twoPriceMass feasible seller theta q
  probability_low : acceptedProbability (twoPriceMass feasible seller theta) false = 1 / (1 + theta)
  probability_high : acceptedProbability (twoPriceMass feasible seller theta) true =
    theta / (1 + theta)
  mean : priceMean (acceptedProbability (twoPriceMass feasible seller theta)) offeredPrice =
    1 + 2 * theta / (1 + theta)
  variance : priceVariance (acceptedProbability (twoPriceMass feasible seller theta)) offeredPrice =
    4 * theta / (1 + theta) ^ 2
  derivative : HasDerivAt
    (fun t ↦ priceVariance (acceptedProbability (twoPriceMass feasible seller t)) offeredPrice)
    (4 * (1 - theta) / (1 + theta) ^ 3) theta
  positive : 0 < theta →
    0 < priceVariance (acceptedProbability (twoPriceMass feasible seller theta)) offeredPrice
  endpoints : acceptedProbability (twoPriceMass feasible seller 0) false = 1 ∧
    acceptedProbability (twoPriceMass feasible seller 0) true = 0 ∧
    priceVariance (acceptedProbability (twoPriceMass feasible seller 0)) offeredPrice = 0 ∧
    acceptedProbability (twoPriceMass feasible seller 1) false = 1 / 2 ∧
    acceptedProbability (twoPriceMass feasible seller 1) true = 1 / 2 ∧
    priceVariance (acceptedProbability (twoPriceMass feasible seller 1)) offeredPrice = 1

theorem two_price_consequences (theta : ℝ) (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    TwoPriceConsequences feasible seller theta := by
  have hm := two_price_masses feasible hfeasible seller hs theta
  have hp := two_price_probabilities feasible hfeasible seller hs theta
  have hden : 0 < 1 + theta := by linarith [htheta.1]
  refine ⟨hm.1,hm.2,two_price_total feasible hfeasible seller hs theta,?_,?_,hp.1,hp.2,
    two_price_mean feasible hfeasible seller hs theta hden.ne',
    two_price_variance feasible hfeasible seller hs theta,
    two_price_variance_derivative feasible hfeasible seller hs theta htheta.1,?_,
    two_price_endpoints feasible hfeasible seller hs⟩
  · rw [two_price_total feasible hfeasible seller hs]
    positivity
  · intro q
    cases q with
    | false => rw [hm.1]; norm_num
    | true => rw [hm.2]; exact div_nonneg htheta.1 (by norm_num)
  · intro ht
    rw [two_price_variance feasible hfeasible seller hs]
    exact div_pos (mul_pos (by norm_num) ht) (sq_pos_of_pos hden)

end
end MindFormal.MarketComparisonMath
