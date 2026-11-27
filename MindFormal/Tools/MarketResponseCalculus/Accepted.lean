import MindFormal.Tools.MarketComparisonMath.Variance
import Mathlib
set_option linter.style.header false

/-! Finite accepted masses: normalization, signed response and finite ordering.
The masses are those of the chosen encounter instrument, before conditioning. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open scoped BigOperators
open MindFormal.MarketComparisonMath

variable {K : Type*} [Fintype K]

def covariance (P f g : K → ℝ) : ℝ :=
  (∑ i, P i * f i * g i) - priceMean P f * priceMean P g

def CoOrdered (price score : K → ℝ) : Prop :=
  ∀ i j, price i ≤ price j → score i ≤ score j

def SupportOrdered (P price score : K → ℝ) : Prop :=
  ∀ i j, 0 < P i → 0 < P j → price i ≤ price j → score i ≤ score j

theorem covariance_pair (P f g : K → ℝ) (hP : ∑ i, P i = 1) :
    covariance P f g = (1 / 2 : ℝ) *
      ∑ i, ∑ j, P i * P j * (f i - f j) * (g i - g j) := by
  have row i : (∑ j, P i * P j * (f i - f j) * (g i - g j)) =
      P i * f i * g i - P i * f i * priceMean P g -
        P i * g i * priceMean P f + P i * ∑ j, P j * f j * g j := by
    calc
      _ = ∑ j, ((P i * f i * g i) * P j -
          (P i * f i) * (P j * g j) - (P i * g i) * (P j * f j) +
          P i * (P j * f j * g j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hP, mul_one, priceMean]
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hP, one_mul, covariance, priceMean]
  ring

omit [Fintype K] in
theorem ordered_product {price f g : K → ℝ}
    (hf : CoOrdered price f) (hg : CoOrdered price g) (i j : K) :
    0 ≤ (f i - f j) * (g i - g j) := by
  rcases le_total (price i) (price j) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf i j h))
      (sub_nonpos.mpr (hg i j h))
  · exact mul_nonneg (sub_nonneg.mpr (hf j i h)) (sub_nonneg.mpr (hg j i h))

omit [Fintype K] in
theorem weighted_ordered_product {P price f g : K → ℝ} (hn : ∀ i, 0 ≤ P i)
    (hf : SupportOrdered P price f) (hg : SupportOrdered P price g) (i j : K) :
    0 ≤ P i * P j * (f i - f j) * (g i - g j) := by
  by_cases hi : P i = 0
  · simp [hi]
  by_cases hj : P j = 0
  · simp [hj]
  have hi' := lt_of_le_of_ne (hn i) (Ne.symm hi)
  have hj' := lt_of_le_of_ne (hn j) (Ne.symm hj)
  have hp : 0 ≤ (f i - f j) * (g i - g j) := by
    rcases le_total (price i) (price j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf i j hi' hj' h))
        (sub_nonpos.mpr (hg i j hi' hj' h))
    · exact mul_nonneg (sub_nonneg.mpr (hf j i hj' hi' h))
        (sub_nonneg.mpr (hg j i hj' hi' h))
  simpa only [mul_assoc] using mul_nonneg (mul_nonneg (hn i) (hn j)) hp

theorem covariance_nonnegative (P price f g : K → ℝ)
    (hP : ∑ i, P i = 1) (hn : ∀ i, 0 ≤ P i)
    (hf : SupportOrdered P price f) (hg : SupportOrdered P price g) :
    0 ≤ covariance P f g := by
  rw [covariance_pair P f g hP]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    weighted_ordered_product hn hf hg i j

theorem covariance_positive (P price score : K → ℝ)
    (hP : ∑ i, P i = 1) (hn : ∀ i, 0 ≤ P i)
    (hs : SupportOrdered P price score) {i j : K}
    (hi : 0 < P i) (hj : 0 < P j) (hp : price i < price j)
    (he : score i < score j) : 0 < covariance P price score := by
  have ht a b : 0 ≤ P a * P b * (price a - price b) * (score a - score b) := by
    exact weighted_ordered_product hn (fun _ _ _ _ h ↦ h) hs a b
  have hij : 0 < P i * P j * (price i - price j) * (score i - score j) := by
    have h := mul_pos (mul_pos hi hj)
      (mul_pos_of_neg_of_neg (sub_neg.mpr hp) (sub_neg.mpr he))
    simpa only [mul_assoc] using h
  have hrow := Finset.single_le_sum (fun b _ ↦ ht i b) (Finset.mem_univ j)
  have hall : (∑ b, P i * P b * (price i - price b) * (score i - score b)) ≤
      ∑ a, ∑ b, P a * P b * (price a - price b) * (score a - score b) := Finset.single_le_sum
    (fun a _ ↦ Finset.sum_nonneg (fun b _ ↦ ht a b)) (Finset.mem_univ i)
  rw [covariance_pair P price score hP]
  exact mul_pos (by norm_num) (hij.trans_le (hrow.trans hall))

theorem accepted_derivative (F : ℝ → K → ℝ) (dot : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x)
    (ha : 0 < ∑ i, F x i) (i : K) :
    HasDerivAt (fun y ↦ acceptedProbability (F y) i)
      ((dot i - acceptedProbability (F x) i * ∑ j, dot j) / ∑ j, F x j) x := by
  have hsum := HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦ hd j)
  convert (hd i).div hsum ha.ne' using 1
  · rfl
  · dsimp [acceptedProbability]
    field_simp

def elasticity (F : ℝ → K → ℝ) (dot : K → ℝ) (x : ℝ) (i : K) : ℝ :=
  dot i / F x i

theorem accepted_elasticity_derivative (F : ℝ → K → ℝ) (dot : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x)
    (ha : 0 < ∑ i, F x i) (hz : ∀ i, F x i = 0 → dot i = 0) (i : K) :
    HasDerivAt (fun y ↦ acceptedProbability (F y) i)
      (acceptedProbability (F x) i *
        (elasticity F dot x i - priceMean (acceptedProbability (F x)) (elasticity F dot x))) x := by
  have hs : priceMean (acceptedProbability (F x)) (elasticity F dot x) =
      (∑ j, dot j) / ∑ j, F x j := by
    dsimp [priceMean, acceptedProbability, elasticity]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : F x j = 0
    · simp [hj, hz j hj]
    · field_simp [hj]
  convert accepted_derivative F dot x hd ha i using 1
  rw [hs]
  dsimp [acceptedProbability, elasticity]
  by_cases hi : F x i = 0
  · simp [hi, hz i hi]
  · field_simp [hi]

theorem mean_covariance_derivative (F : ℝ → K → ℝ) (dot price : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x)
    (ha : 0 < ∑ i, F x i) (hz : ∀ i, F x i = 0 → dot i = 0) :
    HasDerivAt (fun y ↦ priceMean (acceptedProbability (F y)) price)
      (covariance (acceptedProbability (F x)) price (elasticity F dot x)) x := by
  have h := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦
    (accepted_elasticity_derivative F dot x hd ha hz i).mul_const (price i))
  convert h using 1
  · rfl
  · let P := acceptedProbability (F x)
    let e := elasticity F dot x
    change covariance P price e = ∑ i, P i * (e i - priceMean P e) * price i
    calc
      covariance P price e = ∑ i,
          (P i * price i * e i - (P i * price i) * priceMean P e) := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, covariance, priceMean]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem mean_difference_pair (P Q f : K → ℝ)
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) :
    priceMean Q f - priceMean P f = (1 / 2 : ℝ) *
      ∑ i, ∑ j, (Q i * P j - Q j * P i) * (f i - f j) := by
  have row i : (∑ j, (Q i * P j - Q j * P i) * (f i - f j)) =
      Q i * f i - Q i * priceMean P f - P i * f i + P i * priceMean Q f := by
    calc
      _ = ∑ j, ((Q i * f i) * P j - Q i * (P j * f j) -
          (P i * f i) * Q j + P i * (Q j * f j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hP, hQ, mul_one, priceMean]
  simp_rw [row]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hP, hQ, one_mul, priceMean]
  ring

/-- Cross-products are the zero-safe form of an increasing likelihood ratio.
They also allow new mass at a previously zero-mass endpoint. -/
theorem accepted_stochastic_order (a b price : K → ℝ)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i)
    (hr : ∀ i j, price i ≤ price j → b i * a j ≤ b j * a i)
    (f : K → ℝ) (hf : CoOrdered price f) :
    priceMean (acceptedProbability a) f ≤ priceMean (acceptedProbability b) f := by
  let P := acceptedProbability a
  let Q := acceptedProbability b
  have hij i j : 0 ≤ (Q i * P j - Q j * P i) * (f i - f j) := by
    have hratio {i j : K} (h : price i ≤ price j) : Q i * P j ≤ Q j * P i := by
      dsimp [P, Q, acceptedProbability]
      simp only [div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hr i j h) (mul_nonneg hB.le hA.le)
    rcases le_total (price i) (price j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hratio h))
        (sub_nonpos.mpr (hf i j h))
    · exact mul_nonneg (sub_nonneg.mpr (hratio h)) (sub_nonneg.mpr (hf j i h))
  have hn : 0 ≤ priceMean Q f - priceMean P f := by
    rw [mean_difference_pair P Q f (accepted_normalization a hA) (accepted_normalization b hB)]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hij i j)
  exact sub_nonneg.mp hn

omit [Fintype K] in
theorem likelihood_ratio_cross (a b price ratio : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i = a i * ratio i)
    (hr : CoOrdered price ratio) :
    ∀ i j, price i ≤ price j → b i * a j ≤ b j * a i := by
  intro i j hij
  rw [hb i, hb j]
  have h := mul_le_mul_of_nonneg_left (hr i j hij) (mul_nonneg (ha i) (ha j))
  nlinarith only [h]

omit [Fintype K] in
theorem support_ratio_cross (a b price : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, a i = 0 → b i = 0)
    (hr : ∀ i j, 0 < a i → 0 < a j → price i ≤ price j → b i / a i ≤ b j / a j) :
    ∀ i j, price i ≤ price j → b i * a j ≤ b j * a i := by
  intro i j hij
  by_cases hi : a i = 0
  · simp [hi, hz i hi]
  by_cases hj : a j = 0
  · simp [hj, hz j hj]
  have hi' := lt_of_le_of_ne (ha i) (Ne.symm hi)
  have hj' := lt_of_le_of_ne (ha j) (Ne.symm hj)
  exact (div_le_div_iff₀ hi' hj').mp (hr i j hi' hj' hij)

end
end MindFormal.MarketResponseCalculus
