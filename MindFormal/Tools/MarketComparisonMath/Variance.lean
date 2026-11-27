import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
set_option linter.style.header false

/-! Finite accepted-mass normalization and its exact pairwise variance. -/

namespace MindFormal.MarketComparisonMath
noncomputable section
open scoped BigOperators

variable {K : Type*} [Fintype K]

def acceptedProbability (mass : K → ℝ) (i : K) : ℝ := mass i / ∑ j, mass j

def priceMean (P price : K → ℝ) : ℝ := ∑ i, P i * price i

def priceVariance (P price : K → ℝ) : ℝ :=
  ∑ i, P i * (price i - priceMean P price) ^ 2

theorem accepted_normalization (mass : K → ℝ) (h : 0 < ∑ i, mass i) :
    ∑ i, acceptedProbability mass i = 1 := by
  simp only [acceptedProbability,← Finset.sum_div]
  exact div_self h.ne'

theorem variance_pair_identity (P price : K → ℝ) (hP : ∑ i, P i = 1) :
    priceVariance P price = (1 / 2 : ℝ) *
      ∑ i, ∑ j, P i * P j * (price i - price j) ^ 2 := by
  let mu := priceMean P price
  let second := ∑ i, P i * price i ^ 2
  have hvar : priceVariance P price = second - mu ^ 2 := by
    calc
      priceVariance P price = ∑ i,
          (P i * price i ^ 2 - (2 * mu) * (P i * price i) + mu ^ 2 * P i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [priceVariance,mu]
        ring
      _ = second - mu ^ 2 := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hP]
        dsimp [second,mu,priceMean]
        ring
  have hrow i : (∑ j, P i * P j * (price i - price j) ^ 2) =
      P i * price i ^ 2 - (2 * P i * price i) * mu + P i * second := by
    calc
      (∑ j, P i * P j * (price i - price j) ^ 2) =
          ∑ j, ((P i * price i ^ 2) * P j -
            (2 * P i * price i) * (P j * price j) + P i * (P j * price j ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hP]
        dsimp [second,mu,priceMean]
        ring
  rw [hvar]
  simp_rw [hrow]
  have hfactor : (∑ i, 2 * P i * price i) = 2 * mu := by
    simp only [mul_assoc,← Finset.mul_sum]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.sum_mul,hfactor,hP]
  dsimp [second]
  ring

theorem variance_nonnegative (P price : K → ℝ) (hP : ∀ i, 0 ≤ P i) :
    0 ≤ priceVariance P price :=
  Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hP i) (sq_nonneg _))

/-- Zero mass is permitted at every individual grid point. Positive total mass
is the only normalization reserve; distinct grid labels with equal prices do not count. -/
theorem accepted_variance_positive_iff (mass price : K → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (htotal : 0 < ∑ i, mass i) :
    0 < priceVariance (acceptedProbability mass) price ↔
      ∃ i j, price i < price j ∧ 0 < mass i * mass j := by
  let P := acceptedProbability mass
  have hP : ∀ i, 0 ≤ P i := fun i ↦ div_nonneg (hm i) htotal.le
  have hterm i j : 0 ≤ P i * P j * (price i - price j) ^ 2 :=
    mul_nonneg (mul_nonneg (hP i) (hP j)) (sq_nonneg _)
  have hpair := variance_pair_identity P price (accepted_normalization mass htotal)
  constructor
  · intro hv
    have hsum : 0 < ∑ i, ∑ j, P i * P j * (price i - price j) ^ 2 := by linarith
    obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hterm i j))).mp hsum
    obtain ⟨j,_,hij⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hterm i j)).mp hi
    have hmi : mass i ≠ 0 := by
      intro hz
      simp [P,acceptedProbability,hz] at hij
    have hmj : mass j ≠ 0 := by
      intro hz
      simp [P,acceptedProbability,hz] at hij
    have hmi' : 0 < mass i := lt_of_le_of_ne (hm i) hmi.symm
    have hmj' : 0 < mass j := lt_of_le_of_ne (hm j) hmj.symm
    have hne : price i ≠ price j := by
      intro hz
      simp only [hz,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hij
      exact lt_irrefl _ hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i,j,hlt,mul_pos hmi' hmj'⟩
    · exact ⟨j,i,hgt,mul_pos hmj' hmi'⟩
  · rintro ⟨i,j,hij,hmij⟩
    have hpp : 0 < P i * P j := by
      dsimp [P,acceptedProbability]
      rw [div_mul_div_comm]
      exact div_pos hmij (mul_pos htotal htotal)
    have ht : 0 < P i * P j * (price i - price j) ^ 2 :=
      mul_pos hpp (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hij)))
    have hrow := Finset.single_le_sum (fun j _ ↦ hterm i j) (Finset.mem_univ j)
    have hall : (∑ j, P i * P j * (price i - price j) ^ 2) ≤
        ∑ k, ∑ j, P k * P j * (price k - price j) ^ 2 :=
      Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg (fun j _ ↦ hterm k j)) (Finset.mem_univ i)
    have hsum : 0 < ∑ i, ∑ j, P i * P j * (price i - price j) ^ 2 :=
      ht.trans_le (hrow.trans hall)
    linarith

/-- A genuinely one-price positive-mass distribution has zero variance, even
if other prices are displayed with zero accepted mass. -/
theorem one_price_variance (mass price : K → ℝ) (htotal : 0 < ∑ i, mass i)
    (c : ℝ) (hprice : ∀ i, mass i ≠ 0 → price i = c) :
    priceVariance (acceptedProbability mass) price = 0 := by
  rw [variance_pair_identity _ _ (accepted_normalization mass htotal)]
  have hz i j : acceptedProbability mass i * acceptedProbability mass j *
      (price i - price j) ^ 2 = 0 := by
    by_cases hi : mass i = 0
    · simp [acceptedProbability,hi]
    by_cases hj : mass j = 0
    · simp [acceptedProbability,hj]
    simp [hprice i hi,hprice j hj]
  simp only [hz,Finset.sum_const_zero,mul_zero]

structure FiniteVarianceConsequences (mass price : K → ℝ) : Prop where
  normalized : ∑ i, acceptedProbability mass i = 1
  nonnegative : ∀ i, 0 ≤ acceptedProbability mass i
  variance_nonnegative : 0 ≤ priceVariance (acceptedProbability mass) price
  pair_identity : priceVariance (acceptedProbability mass) price = (1 / 2 : ℝ) *
    ∑ i, ∑ j, acceptedProbability mass i * acceptedProbability mass j *
      (price i - price j) ^ 2
  positive_iff : 0 < priceVariance (acceptedProbability mass) price ↔
    ∃ i j, price i < price j ∧ 0 < mass i * mass j
  one_price : ∀ c, (∀ i, mass i ≠ 0 → price i = c) →
    priceVariance (acceptedProbability mass) price = 0

theorem finite_variance_consequences (mass price : K → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (htotal : 0 < ∑ i, mass i) :
    FiniteVarianceConsequences mass price := by
  have hp : ∀ i, 0 ≤ acceptedProbability mass i := fun i ↦ div_nonneg (hm i) htotal.le
  exact ⟨accepted_normalization mass htotal,hp,variance_nonnegative _ _ hp,
    variance_pair_identity _ _ (accepted_normalization mass htotal),
    accepted_variance_positive_iff mass price hm htotal,
    one_price_variance mass price htotal⟩

end
end MindFormal.MarketComparisonMath
