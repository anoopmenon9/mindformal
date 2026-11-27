import MindFormal.Tools.A617Market.AuctionBook
import MindFormal.Tools.A617Market.AuctionLearning
import MindFormal.Tools.MarketResponseCalculus.Noise

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open MarketComparisonMath MarketResponseCalculus
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def emptyTwoQuoteBook (high : ℝ) : Book Bool Bool :=
  ⟨fun buyer ↦ if buyer then high else 0,fun buyer ↦ if buyer then 0 else 1,[],0⟩

def twoQuoteTrial (low high : ℝ) (lowAsk highBid : Bool) : Option Bool :=
  ((run (twoPrice low high) (emptyTwoQuoteBook high)
    [(false,.ask (!lowAsk)),(true,.bid highBid)]).2.getD 1 none).map Fill.paid

/-- The ask arrives first, and is the paid price. Low fills on either bid;
high fills only on the high bid. Both commitments are funded and reserved. -/
theorem twoQuoteTrial_eq {low high : ℝ} (hl : 0≤low) (hh : low<high)
    (lowAsk highBid : Bool) :
    twoQuoteTrial low high lowAsk highBid=
      if lowAsk then some false else if highBid then some true else none := by
  have hH : 0≤high := hl.trans hh.le
  cases lowAsk <;> cases highBid <;>
    simp [twoQuoteTrial,run,step,matchOrder,reserve,best,executable,
      emptyTwoQuoteBook,twoPrice,hl,hh.le,hH,not_le.mpr hh,Function.update]

def twoQuoteMass (low high l theta : ℝ) (paid : Bool) : ℝ :=
  ∑ lowAsk : Bool,∑ highBid : Bool,
    (if lowAsk then l else 1-l)*(if highBid then theta else 1-theta)*
      (if twoQuoteTrial low high lowAsk highBid=some paid then 1 else 0)

theorem twoQuoteMass_eq {low high : ℝ} (hl : 0≤low) (hh : low<high) (l theta : ℝ) :
    twoQuoteMass low high l theta=(fun paid ↦ if paid then theta*(1-l) else l) := by
  funext paid
  cases paid <;> simp [twoQuoteMass,twoQuoteTrial_eq hl hh] <;> ring

theorem twoQuote_acceptance {low high : ℝ} (hl : 0≤low) (hh : low<high) (l theta : ℝ) :
    (∑ paid,twoQuoteMass low high l theta paid)=l+theta*(1-l) := by
  rw [twoQuoteMass_eq hl hh]
  simp [add_comm]

theorem twoQuote_distribution {low high l theta : ℝ} (hl : 0≤low) (hh : low<high)
    (ha : l+theta*(1-l)≠0) :
    acceptedProbability (twoQuoteMass low high l theta)=twoMass (highFraction theta l) := by
  rw [twoQuoteMass_eq hl hh]
  funext paid
  cases paid <;> simp only [acceptedProbability,Fintype.sum_bool,Bool.false_eq_true,
    ite_false,ite_true,twoMass,highFraction]
  · have ha' : theta*(1-l)+l≠0 := by simpa only [add_comm] using ha
    field_simp [ha,ha']
    ring
  · congr 1
    ring

theorem twoQuote_moments {low high l theta : ℝ} (hl : 0≤low) (hh : low<high)
    (ha : l+theta*(1-l)≠0) :
    priceMean (acceptedProbability (twoQuoteMass low high l theta)) (twoPrice low high)=
      low+(high-low)*highFraction theta l ∧
    priceVariance (acceptedProbability (twoQuoteMass low high l theta)) (twoPrice low high)=
      (high-low)^2*highFraction theta l*(1-highFraction theta l) := by
  rw [twoQuote_distribution hl hh ha]
  constructor
  · simp [priceMean,twoMass,twoPrice]
    ring
  · simpa only [two_mass_probability] using two_price_variance low high (highFraction theta l)

theorem quote_experienced_returns {low high : ℝ} (hl : 0≤low) (hh : low<high)
    (theta cost : ℝ) :
    (∑ b : Bool,(if b then theta else 1-theta)*
      (match twoQuoteTrial low high true b with
        | some p => twoPrice low high p-cost | none => 0))=low-cost ∧
    (∑ b : Bool,(if b then theta else 1-theta)*
      (match twoQuoteTrial low high false b with
        | some p => twoPrice low high p-cost | none => 0))=theta*(high-cost) := by
  simp [twoQuoteTrial_eq hl hh,twoPrice]
  ring

theorem twoQuote_improvement {low high l theta : ℝ} (hl : 0≤low) (hh : low<high)
    (ht : 0<theta) (ht1 : theta≤1) (hp : 1/2<l) (hp1 : l≤1) :
    |priceMean (acceptedProbability (twoQuoteMass low high l theta)) (twoPrice low high)-low|<
      |priceMean (acceptedProbability (twoQuoteMass low high (1/2) theta)) (twoPrice low high)-low| ∧
    priceVariance (acceptedProbability (twoQuoteMass low high l theta)) (twoPrice low high)<
      priceVariance (acceptedProbability (twoQuoteMass low high (1/2) theta)) (twoPrice low high) := by
  have hd : 0<l+theta*(1-l) := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hp1)]
  have hz : 0<(1/2:ℝ)+theta*(1-1/2) := by linarith
  obtain ⟨hm,hv⟩ := twoQuote_moments hl hh (ne_of_gt hd)
  obtain ⟨hzm,hzv⟩ := twoQuote_moments hl hh (ne_of_gt hz)
  have hzF : highFraction theta (1/2)=theta/(1+theta) := by
    unfold highFraction
    have : 1+theta≠0 := by linarith
    field_simp
    ring
  obtain ⟨hn,hi,_,hvi⟩ := highFraction_improves ht ht1 hp hp1
  rw [hm,hzm,hv,hzv,hzF]
  have hw : 0<high-low := sub_pos.mpr hh
  constructor
  · rw [add_sub_cancel_left,add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg hw.le hn),
      abs_of_nonneg (mul_nonneg hw.le (div_pos ht (by linarith)).le)]
    exact mul_lt_mul_of_pos_left hi hw
  · simpa only [mul_assoc] using mul_lt_mul_of_pos_left hvi (sq_pos_of_pos hw)

end
end MindFormal.A617Market.Auction
