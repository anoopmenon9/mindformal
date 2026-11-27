import MindFormal.Tools.GroupsWorld.CertifiedWaiting
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Probability.ProbabilityMassFunction.Binomial
set_option linter.style.header false

/-! Adapted binary trials dominate the independent Bernoulli comparison.
The actual trials need not be independent. Their probabilities are conditioned
on the entire past, and no future certificate-survival event is conditioned on. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def comparisonPolynomial (p : ℕ → ℝ) (m : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range m, (C (1-p j) + C (p j) * X)

def bernoulliTail (p : ℕ → ℝ) (m L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, (comparisonPolynomial p m).coeff j

theorem bernoulliTail_zero (p : ℕ → ℝ) (m : ℕ) : bernoulliTail p m 0 = 0 := by
  simp [bernoulliTail]

theorem bernoulliTail_start (p : ℕ → ℝ) (L : ℕ) :
    bernoulliTail p 0 L = if L = 0 then 0 else 1 := by
  cases L <;> simp [bernoulliTail, comparisonPolynomial, Polynomial.coeff_one]

theorem comparison_coefficient_succ (p : ℕ → ℝ) (m j : ℕ) :
    (comparisonPolynomial p (m+1)).coeff j =
      (1-p m) * (comparisonPolynomial p m).coeff j +
        if j = 0 then 0 else p m * (comparisonPolynomial p m).coeff (j-1) := by
  rw [comparisonPolynomial, Finset.prod_range_succ]
  change ((comparisonPolynomial p m) * (C (1-p m) + C (p m) * X)).coeff j = _
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc]
  cases j with
  | zero => simp [mul_comm]
  | succ j => simp [Polynomial.coeff_mul_C, mul_comm]

theorem bernoulliTail_step (p : ℕ → ℝ) (m L : ℕ) :
    bernoulliTail p (m+1) (L+1) =
      (1-p m) * bernoulliTail p m (L+1) + p m * bernoulliTail p m L := by
  unfold bernoulliTail
  simp_rw [comparison_coefficient_succ]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
  rw [Finset.mul_sum]
  simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem adapted_count_cdf_step (past : MeasurableSpace Ω) (hpast : past ≤ mΩ)
    (count next : Ω → ℕ) (success : Set Ω)
    (hc : Measurable[past] count) (hs : MeasurableSet[mΩ] success)
    (hn : ∀ ω, next ω = count ω + if ω ∈ success then 1 else 0)
    {p : ℝ} (hp : ∀ᵐ ω ∂μ,
      p ≤ μ[success.indicator (1 : Ω → ℝ) | past] ω) (L : ℕ) :
    μ.real {ω | next ω < L+1} ≤
      (1-p) * μ.real {ω | count ω < L+1} + p * μ.real {ω | count ω < L} := by
  have hlevel : MeasurableSet[past] {ω | count ω = L} := hc (measurableSet_singleton L)
  have hlev : MeasurableSet[mΩ] {ω | count ω = L} := hpast _ hlevel
  have hdiff : MeasurableSet[mΩ] ({ω | count ω = L} \ success) := hlev.diff hs
  have hbound := GroupsWorld.certified_survival_step (mΩ := mΩ) (μ := μ) hpast hlevel hs
    (Set.Subset.refl ({ω | count ω = L} \ success))
    (by filter_upwards [hp] with ω hω _; exact hω)
  have hpart : {ω | count ω < L+1} = {ω | count ω < L} ∪ {ω | count ω = L} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union]
    omega
  have hnext : {ω | next ω < L+1} =
      {ω | count ω < L} ∪ ({ω | count ω = L} \ success) := by
    ext ω
    change (next ω < L+1) ↔ count ω < L ∨ count ω = L ∧ ω ∉ success
    rw [hn]
    by_cases hw : ω ∈ success <;> simp only [hw, ite_true, ite_false, not_true_eq_false,
      not_false_eq_true, and_false, and_true, or_false, Nat.add_zero] <;> omega
  have hd : Disjoint {ω | count ω < L} {ω | count ω = L} := by
    rw [Set.disjoint_left]
    intro ω hω he
    simp only [mem_ofPred_eq] at hω he
    omega
  rw [hpart, measureReal_union hd hlev, hnext,
    measureReal_union (hd.mono_right sdiff_subset) hdiff]
  linarith

/-- The independent-comparison polynomial bounds every lower tail of an
adapted counting process with the stated full-past conditional probabilities. -/
theorem adapted_bernoulli_domination (past : ℕ → MeasurableSpace Ω)
    (hsub : ∀ m, past m ≤ mΩ) (count : ℕ → Ω → ℕ) (success : ℕ → Set Ω)
    (hc : ∀ m, Measurable[past m] (count m)) (hs : ∀ m, MeasurableSet (success m))
    (hzero : ∀ ω, count 0 ω = 0)
    (hnext : ∀ m ω, count (m + 1) ω = count m ω + if ω ∈ success m then 1 else 0)
    (p : ℕ → ℝ) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hlower : ∀ m, ∀ᵐ ω ∂μ, p m ≤
      μ[(success m).indicator (1 : Ω → ℝ) | past m] ω) (m L : ℕ) :
    μ.real {ω | count m ω < L} ≤ bernoulliTail p m L := by
  induction m generalizing L with
  | zero =>
    rw [bernoulliTail_start]
    cases L <;> simp [hzero]
  | succ m ih =>
    cases L with
    | zero => simp [bernoulliTail_zero]
    | succ L =>
      have he := adapted_count_cdf_step (past m) (hsub m) (count m) (count (m+1))
        (success m) (hc m) (hs m) (hnext m) (hlower m) L
      rw [bernoulliTail_step]
      exact he.trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih (L+1)) (sub_nonneg.mpr (hp m).2))
        (mul_le_mul_of_nonneg_left (ih L) (hp m).1))

end
end MindFormal.A595Trade
