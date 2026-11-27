import MindFormal.Tools.A617Market.FiniteLaw

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A678NativeRoles
noncomputable section
open A617Market MarketComparisonMath
open scoped BigOperators

variable {K : Type*} [Fintype K]

/-- A single accepted price atom loses at most conditional total variation. -/
theorem atom_tv (P Q : K → ℝ) (sP : ∑ k, P k = 1) (sQ : ∑ k, Q k = 1) (i : K) :
    |P i - Q i| ≤ tv P Q := by
  classical
  have h := expectation_range P Q (fun k ↦ if k = i then 1 else 0) sP sQ 0 1
    (fun k ↦ by split_ifs <;> norm_num)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sub_zero, one_mul] using h

/-- Retain both ordered cross terms in the complete finite pair sum. -/
theorem variance_two_atoms (P grid : K → ℝ) (sP : ∑ k, P k = 1)
    (hP : ∀ k, 0 ≤ P k) (i j : K) (hij : i ≠ j) :
    P i * P j * (grid j - grid i) ^ 2 ≤ priceVariance P grid := by
  classical
  let term := fun i j ↦ P i * P j * (grid i - grid j) ^ 2
  have hn i j : 0 ≤ term i j := mul_nonneg (mul_nonneg (hP i) (hP j)) (sq_nonneg _)
  have hrow i j : term i j ≤ ∑ k, term i k :=
    Finset.single_le_sum (fun k _ ↦ hn i k) (Finset.mem_univ j)
  have htwo : (∑ k, term i k) + (∑ k, term j k) ≤ ∑ l, ∑ k, term l k := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l ↦ ∑ k, term l k)
      (Finset.subset_univ ({i, j} : Finset K))
      (fun l _ _ ↦ Finset.sum_nonneg (fun k _ ↦ hn l k))
    simpa only [Finset.sum_pair hij] using h
  have hboth := (add_le_add (hrow i j) (hrow j i)).trans htwo
  rw [variance_pair_identity P grid sP]
  dsimp [term] at hboth
  nlinarith [sq_nonneg (grid j - grid i)]

/-- The two transferred masses give a quantitative strictly positive
variance, without discarding the other prices. -/
theorem conditional_variance_lower (P Q grid : K → ℝ)
    (sP : ∑ k, P k = 1) (sQ : ∑ k, Q k = 1) (hP : ∀ k, 0 ≤ P k)
    (d : ℝ) (hd : tv P Q ≤ d) (i j : K) (hp : grid i < grid j)
    (hi : d < Q i) (hj : d < Q j) :
    (Q i - d ≤ P i ∧ Q j - d ≤ P j) ∧
      (Q i - d) * (Q j - d) * (grid j - grid i) ^ 2 ≤ priceVariance P grid ∧
      0 < (Q i - d) * (Q j - d) * (grid j - grid i) ^ 2 := by
  have hli : Q i - d ≤ P i := by have h := (abs_le.mp ((atom_tv P Q sP sQ i).trans hd)).1; linarith
  have hlj : Q j - d ≤ P j := by have h := (abs_le.mp ((atom_tv P Q sP sQ j).trans hd)).1; linarith
  have hij : i ≠ j := by intro h; subst j; exact lt_irrefl _ hp
  have hm := mul_le_mul hli hlj (sub_nonneg.mpr hj.le) (hP i)
  exact ⟨⟨hli, hlj⟩,
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (variance_two_atoms P grid sP hP i j hij),
    mul_pos (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)) (sq_pos_of_pos (sub_pos.mpr hp))⟩

end
end MindFormal.A678NativeRoles
