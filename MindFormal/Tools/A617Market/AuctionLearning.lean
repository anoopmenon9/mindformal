import MindFormal.Tools.A617Market.FiniteLaw
import MindFormal.Tools.A617Market.Gaussian
import MindFormal.Tools.MarketResponseCalculus.Accepted

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open MarketComparisonMath MarketResponseCalculus
open scoped BigOperators

variable {K : Type*} [Fintype K]

theorem covariance_add (P f g r : K → ℝ) :
    covariance P (fun k ↦ f k+g k) r=covariance P f r+covariance P g r := by
  simp only [covariance,priceMean,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem covariance_scale (P f r : K → ℝ) (c : ℝ) :
    covariance P (fun k ↦ c*f k) r=c*covariance P f r := by
  have he k : P k*(c*f k)*r k=c*(P k*f k*r k) := by ring
  have hf k : P k*(c*f k)=c*(P k*f k) := by ring
  have he' : (∑ k,P k*(c*f k)*r k)=c*∑ k,P k*f k*r k := by
    simp_rw [he]
    exact (Finset.mul_sum _ _ _).symm
  have hf' : (∑ k,P k*(c*f k))=c*∑ k,P k*f k := by
    simp_rw [hf]
    exact (Finset.mul_sum _ _ _).symm
  simp only [covariance,priceMean,he',hf']
  ring

theorem covariance_constant (P r : K → ℝ) (c : ℝ) (hP : ∑ k,P k=1) :
    covariance P (fun _ ↦ c) r=0 := by
  have he : (∑ k,P k*c*r k)=c*∑ k,P k*r k := by
    calc
      _ = ∑ k,c*(P k*r k) := Finset.sum_congr rfl (fun k _ ↦ by ring)
      _ = _ := (Finset.mul_sum _ _ _).symm
  simp only [covariance,priceMean,he,← Finset.sum_mul,hP,one_mul]
  ring

theorem covariance_centered_square (P p r : K → ℝ) (hP : ∑ k,P k=1) :
    covariance P (fun k ↦ (p k-priceMean P p)^2) r=
      covariance P (fun k ↦ p k^2) r-2*priceMean P p*covariance P p r := by
  have he : (fun k ↦ (p k-priceMean P p)^2)=
      fun k ↦ (p k^2+(-2*priceMean P p)*p k)+(priceMean P p)^2 := by
    funext k
    ring
  rw [he,covariance_add,covariance_add,covariance_scale,covariance_constant _ _ _ hP]
  ring

/-- Selected stationary accepted masses or finite expected counts include
the full mental, book and occupancy response. Zero atoms use the unlogged
derivative, while this elasticity form requires their printed zero-safe
derivative condition. -/
theorem concentrating_response (F : ℝ → K → ℝ) (dot p : K → ℝ) (x benchmark : ℝ)
    (hd : ∀ k,HasDerivAt (fun y ↦ F y k) (dot k) x)
    (ha : 0 < ∑ k,F x k) (hz : ∀ k,F x k=0 → dot k=0) :
    HasDerivAt (fun y ↦ priceMean (acceptedProbability (F y)) (fun k ↦ (p k-benchmark)^2))
      (covariance (acceptedProbability (F x)) (fun k ↦ (p k-benchmark)^2)
        (elasticity F dot x)) x ∧
    HasDerivAt (fun y ↦ priceVariance (acceptedProbability (F y)) p)
      (covariance (acceptedProbability (F x))
        (fun k ↦ (p k-priceMean (acceptedProbability (F x)) p)^2) (elasticity F dot x)) x := by
  refine ⟨mean_covariance_derivative F dot _ x hd ha hz,?_⟩
  have hm := mean_covariance_derivative F dot p x hd ha hz
  have hs := mean_covariance_derivative F dot (fun k ↦ p k^2) x hd ha hz
  have he (y : ℝ) : priceVariance (acceptedProbability (F y)) p=
      priceMean (acceptedProbability (F y)) (fun k ↦ p k^2)-
        (priceMean (acceptedProbability (F y)) p)^2 := by
    by_cases hy : ∑ k,F y k=0
    · simp [priceVariance,priceMean,acceptedProbability,hy]
    · have hn : ∑ k,acceptedProbability (F y) k=1 := by
        simp only [acceptedProbability,← Finset.sum_div]
        exact div_self hy
      have hh := centered_second (acceptedProbability (F y)) p hn 0
      simp only [sub_zero,priceMean] at hh ⊢
      linarith
  have hh := hs.sub (hm.pow 2)
  simp only [Nat.cast_ofNat,mul_assoc] at hh
  rw [covariance_centered_square _ _ _ (accepted_normalization _ ha)]
  convert hh using 1
  · exact funext he
  · ring

def highFraction (theta lowChance : ℝ) : ℝ :=
  theta*(1-lowChance)/(lowChance+theta*(1-lowChance))

theorem highFraction_improves {theta l : ℝ} (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hl : 1/2 < l) (hl1 : l ≤ 1) :
    0 ≤ highFraction theta l ∧ highFraction theta l < theta/(1+theta) ∧
      theta/(1+theta) ≤ 1/2 ∧
      highFraction theta l*(1-highFraction theta l)<
        (theta/(1+theta))*(1-theta/(1+theta)) := by
  have hd : 0 < l+theta*(1-l) := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hl1)]
  have hd0 : 0 < 1+theta := by linarith
  have hn : 0 ≤ highFraction theta l := div_nonneg
    (mul_nonneg ht.le (sub_nonneg.mpr hl1)) hd.le
  have hlt : highFraction theta l < theta/(1+theta) := by
    unfold highFraction
    apply (div_lt_div_iff₀ hd hd0).mpr
    nlinarith [mul_pos ht (show 0 < 2*l-1 by linarith)]
  have hhalf : theta/(1+theta) ≤ 1/2 := (div_le_iff₀ hd0).mpr (by linarith)
  refine ⟨hn,hlt,hhalf,?_⟩
  nlinarith [mul_pos (sub_pos.mpr hlt)
    (show 0 < 1-theta/(1+theta)-highFraction theta l by linarith)]

theorem highFraction_derivative {theta l : ℝ} (hd : l+theta*(1-l)≠0) :
    HasDerivAt (highFraction theta) (-theta/(l+theta*(1-l))^2) l := by
  have hh := ((hasDerivAt_const l theta).mul ((hasDerivAt_const l 1).sub (hasDerivAt_id l))).div
    ((hasDerivAt_id l).add
      ((hasDerivAt_const l theta).mul ((hasDerivAt_const l 1).sub (hasDerivAt_id l)))) hd
  convert hh using 1
  · rfl
  · dsimp
    congr 1
    ring

theorem same_surplus (buyerValue cost price : ℝ) :
    (buyerValue-price)+(price-cost)=buyerValue-cost := by ring

end
end MindFormal.A617Market.Auction
