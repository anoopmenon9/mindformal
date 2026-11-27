import Mathlib
set_option linter.style.header false

namespace MindFormal.ConditionalMassResponse
noncomputable section
open scoped BigOperators
variable {P : Type*} [Fintype P]

/-- Conditional mean of a finite marked mass. In the market application
these are joint accepted masses, never products of separate acceptances. -/
def mean (mass value : P → ℝ) : ℝ :=
  (∑ i, mass i * value i) / ∑ i, mass i

/-- The conditional variance, in its raw second-moment form. -/
def variance (mass value : P → ℝ) : ℝ :=
  mean mass (fun i ↦ value i ^ 2) - mean mass value ^ 2

/-- PM1.5's normalization derivative, valid at individual zero masses.
Only the total mass must be nonzero. Differentiability is the entry's
explicit response hold; no stationary native realization is asserted. -/
theorem normalized_mass_derivative (f : ℝ → P → ℝ) (df : P → ℝ) (x : ℝ)
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) x)
    (ht : (∑ i, f x i) ≠ 0) (i : P) :
    HasDerivAt (fun t ↦ f t i / ∑ j, f t j)
      ((df i - (f x i / ∑ j, f x j) * ∑ j, df j) / ∑ j, f x j) x := by
  have hd := (hf i).div (HasDerivAt.fun_sum (fun j _ ↦ hf j)) ht
  convert hd using 1
  field_simp

/-- The accepted-mean derivative retains all changes of joint accepted
mass. This unnormalized form does not divide by an individual price mass. -/
theorem mean_derivative (f : ℝ → P → ℝ) (df value : P → ℝ) (x : ℝ)
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) x)
    (ht : (∑ i, f x i) ≠ 0) :
    HasDerivAt (fun t ↦ mean (f t) value)
      (((∑ i, df i * value i) - mean (f x) value * ∑ i, df i) / ∑ i, f x i) x := by
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hf i).mul_const (value i))).div
    (HasDerivAt.fun_sum (fun i _ ↦ hf i)) ht
  convert hd using 1
  · rfl
  · dsimp only [mean]
    field_simp

/-- Raw and centered conditional second moments agree. Nonnegativity of
the masses is needed for a probability interpretation, not this identity. -/
theorem variance_centered (mass value : P → ℝ) (ht : (∑ i, mass i) ≠ 0) :
    variance mass value = mean mass (fun i ↦ (value i - mean mass value) ^ 2) := by
  have hs : (∑ i, mass i * (value i - mean mass value) ^ 2) =
      (∑ i, mass i * value i ^ 2) -
        2 * mean mass value * (∑ i, mass i * value i) +
          mean mass value ^ 2 * ∑ i, mass i := by
    calc
      _ = ∑ i, (mass i * value i ^ 2 -
          (2 * mean mass value) * (mass i * value i) + mean mass value ^ 2 * mass i) :=
        Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  unfold variance
  change _ = (∑ i, mass i * (value i - mean mass value) ^ 2) / ∑ i, mass i
  rw [hs]
  unfold mean
  field_simp
  ring

/-- PM1.5's spread derivative is the centered-square response of the same
accepted masses. The mean's movement is included and cancels by centering;
there is no unconditional sign assertion. -/
theorem variance_derivative (f : ℝ → P → ℝ) (df value : P → ℝ) (x : ℝ)
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) x)
    (ht : (∑ i, f x i) ≠ 0) :
    HasDerivAt (fun t ↦ variance (f t) value)
      ((∑ i, df i * ((value i - mean (f x) value) ^ 2 - variance (f x) value)) /
        ∑ i, f x i) x := by
  have hd := (mean_derivative f df (fun i ↦ value i ^ 2) x hf ht).sub
    ((mean_derivative f df value x hf ht).pow 2)
  have hs : (∑ i, df i * ((value i - mean (f x) value) ^ 2 - variance (f x) value)) =
      (∑ i, df i * value i ^ 2) -
        2 * mean (f x) value * (∑ i, df i * value i) +
          (mean (f x) value ^ 2 - variance (f x) value) * ∑ i, df i := by
    calc
      _ = ∑ i, (df i * value i ^ 2 -
          (2 * mean (f x) value) * (df i * value i) +
          (mean (f x) value ^ 2 - variance (f x) value) * df i) :=
        Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  convert hd using 1
  · rfl
  · rw [hs]
    dsimp only [variance]
    norm_num
    field_simp
    ring

/-- The conditional mean is the mean under the normalized finite weights. -/
theorem mean_eq_weighted (mass value : P → ℝ) :
    mean mass value = ∑ i, (mass i / ∑ j, mass j) * value i := by
  simp only [mean, div_mul_eq_mul_div, Finset.sum_div]

/-- PM1.4's pairwise half-sum equals the variance of normalized weights. -/
theorem variance_half_sum_normalized (p value : P → ℝ) (hp : ∑ i, p i = 1) :
    variance p value = (1 / 2 : ℝ) *
      ∑ i, ∑ j, p i * p j * (value i - value j) ^ 2 := by
  have he : (∑ i, ∑ j, p i * p j * (value i - value j) ^ 2) =
      (∑ i, p i * value i ^ 2) * (∑ j, p j) -
        2 * (∑ i, p i * value i) * (∑ j, p j * value j) +
          (∑ i, p i) * (∑ j, p j * value j ^ 2) := by
    calc
      _ = ∑ i, ∑ j, ((p i * value i ^ 2) * p j -
          (2 * (p i * value i)) * (p j * value j) + p i * (p j * value j ^ 2)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
  unfold variance mean
  rw [hp] at he ⊢
  simp only [div_one] at *
  linarith [he]

/-- PM1.4's spread is the pairwise half-sum of the normalized accepted masses. -/
theorem variance_half_sum (mass value : P → ℝ) (ht : (∑ i, mass i) ≠ 0) :
    variance mass value = (1 / 2 : ℝ) *
      ∑ i, ∑ j, (mass i / ∑ k, mass k) * (mass j / ∑ k, mass k) *
        (value i - value j) ^ 2 := by
  let p := fun i ↦ mass i / ∑ j, mass j
  have hp : ∑ i, p i = 1 := by simp [p, ← Finset.sum_div, ht]
  have hm (v : P → ℝ) : mean p v = mean mass v := by
    unfold mean
    rw [hp, div_one]
    simp only [p, div_mul_eq_mul_div, Finset.sum_div]
  have hv : variance p value = variance mass value := by
    simp only [variance, hm]
  rw [← hv]
  exact variance_half_sum_normalized p value hp

/-- Two different prices with positive mass force strictly positive spread. -/
theorem variance_pos_of_two (mass value : P → ℝ)
    (hn : ∀ i, 0 ≤ mass i) (ht : 0 < ∑ i, mass i)
    (i j : P) (hi : 0 < mass i) (hj : 0 < mass j) (hne : value i ≠ value j) :
    0 < variance mass value := by
  rw [variance_half_sum mass value ht.ne']
  apply mul_pos (by norm_num)
  have hn' a b : 0 ≤ (mass a / ∑ k, mass k) * (mass b / ∑ k, mass k) *
      (value a - value b) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (hn a) ht.le) (div_nonneg (hn b) ht.le)) (sq_nonneg _)
  apply Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg (fun b _ ↦ hn' a b))
  refine ⟨i, Finset.mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun b _ ↦ hn' i b)
  exact ⟨j, Finset.mem_univ _, mul_pos (mul_pos (div_pos hi ht) (div_pos hj ht))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩

/-- Conditional covariance under the same normalized accepted masses. -/
def covariance (mass f g : P → ℝ) : ℝ :=
  mean mass (fun i ↦ f i * g i) - mean mass f * mean mass g

omit [Fintype P] in
/-- A differentiable nonnegative mass has zero derivative at a zero mass.
This derives the zero-support case rather than postulating it. -/
theorem derivative_zero_at_zero (f : ℝ → P → ℝ) (df : P → ℝ) (a : ℝ)
    (hn : ∀ t i, 0 ≤ f t i) (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) a)
    (i : P) (hi : f a i = 0) : df i = 0 := by
  have hm : IsLocalMin (fun t ↦ f t i) a :=
    Filter.Eventually.of_forall fun t ↦ by change f a i ≤ f t i; rw [hi]; exact hn t i
  exact hm.hasDerivAt_eq_zero (hf i)

omit [Fintype P] in
/-- Multiplication by the mass removes its elasticity denominator,
including zero masses by the preceding nonnegativity argument. -/
theorem mass_mul_elasticity (f : ℝ → P → ℝ) (df : P → ℝ) (a : ℝ)
    (hn : ∀ t i, 0 ≤ f t i) (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) a)
    (i : P) : f a i * (df i / f a i) = df i := by
  by_cases hi : f a i = 0
  · rw [hi, derivative_zero_at_zero f df a hn hf i hi]
    simp
  · field_simp

/-- PM1.5's elasticity display on positive accepted support. The raw
normalization theorem remains available at every zero mass. -/
theorem normalized_elasticity_derivative (f : ℝ → P → ℝ) (df : P → ℝ) (a : ℝ)
    (hn : ∀ t i, 0 ≤ f t i) (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) a)
    (ht : (∑ i, f a i) ≠ 0) (i : P) (hi : 0 < f a i) :
    HasDerivAt (fun t ↦ f t i / ∑ j, f t j)
      ((f a i / ∑ j, f a j) *
        (df i / f a i - mean (f a) (fun j ↦ df j / f a j))) a := by
  have hs : (∑ j, f a j * (df j / f a j)) = ∑ j, df j :=
    Finset.sum_congr rfl fun j _ ↦ mass_mul_elasticity f df a hn hf j
  convert normalized_mass_derivative f df a hf ht i using 1
  unfold mean
  rw [hs]
  field_simp [hi.ne']

/-- The mean derivative is accepted-price covariance with elasticity.
The elasticity at zero mass contributes zero, as proved from nonnegativity. -/
theorem mean_covariance_derivative (f : ℝ → P → ℝ) (df value : P → ℝ) (a : ℝ)
    (hn : ∀ t i, 0 ≤ f t i) (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) a)
    (ht : (∑ i, f a i) ≠ 0) :
    HasDerivAt (fun t ↦ mean (f t) value)
      (covariance (f a) value (fun i ↦ df i / f a i)) a := by
  have hs (v : P → ℝ) : (∑ i, f a i * (v i * (df i / f a i))) =
      ∑ i, df i * v i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (f a i * (df i / f a i)) * v i := by ring
      _ = _ := by rw [mass_mul_elasticity f df a hn hf]
  have he : (∑ i, f a i * (df i / f a i)) = ∑ i, df i :=
    Finset.sum_congr rfl fun i _ ↦ mass_mul_elasticity f df a hn hf i
  convert mean_derivative f df value a hf ht using 1
  unfold covariance mean
  rw [hs, he]
  ring

/-- PM1.5's spread derivative is covariance of the centered squared price
with elasticity; the changing mean has already been differentiated. -/
theorem variance_covariance_derivative (f : ℝ → P → ℝ) (df value : P → ℝ) (a : ℝ)
    (hn : ∀ t i, 0 ≤ f t i) (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) a)
    (ht : (∑ i, f a i) ≠ 0) :
    HasDerivAt (fun t ↦ variance (f t) value)
      (covariance (f a) (fun i ↦ (value i - mean (f a) value) ^ 2)
        (fun i ↦ df i / f a i)) a := by
  let v := fun i ↦ (value i - mean (f a) value) ^ 2
  have hs : (∑ i, f a i * (v i * (df i / f a i))) = ∑ i, df i * v i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (f a i * (df i / f a i)) * v i := by ring
      _ = _ := by rw [mass_mul_elasticity f df a hn hf]
  have he : (∑ i, f a i * (df i / f a i)) = ∑ i, df i :=
    Finset.sum_congr rfl fun i _ ↦ mass_mul_elasticity f df a hn hf i
  convert variance_derivative f df value a hf ht using 1
  change covariance (f a) v (fun i ↦ df i / f a i) =
    (∑ i, df i * (v i - variance (f a) value)) / ∑ i, f a i
  unfold covariance
  rw [← variance_centered (f a) value ht]
  change (∑ i, f a i * (v i * (df i / f a i))) / (∑ i, f a i) -
    variance (f a) value * ((∑ i, f a i * (df i / f a i)) / ∑ i, f a i) = _
  rw [hs, he]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end
end MindFormal.ConditionalMassResponse

