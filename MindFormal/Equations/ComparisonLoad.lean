import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false

/-! Complete-pool error accounting for independently chosen comparison loads. -/
namespace MindFormal
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- J13's lower pool, retaining every contributor and clipping each lower load. -/
def comparisonPool (σ : ℝ) (Z d : C → ℝ) : ℝ :=
  σ + ∑ j, max (Z j - d j) 0

/-- J13's target allowance: its own support error plus its comparison share times
the complete pool error, divided by the lower pool. -/
def comparisonTargetError (σ : ℝ) (Z d : C → ℝ) (i : C) : ℝ :=
  (d i + Z i / pool σ Z * ∑ j, d j) / comparisonPool σ Z d

/-- Positive background makes the independently computed lower pool positive. -/
theorem comparisonPool_pos {σ : ℝ} (hσ : 0 < σ) (Z d : C → ℝ) :
    0 < comparisonPool σ Z d :=
  add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- J13: from coefficient-level support bounds, exact fraction subtraction and
clipping give the complete target bill. Neither a target error nor a run is assumed. -/
theorem comparison_target_bound {σ g : ℝ} (hσ : 0 < σ)
    (Z Zbar d : C → ℝ) (hZ : ∀ i, 0 ≤ Z i) (hbar : ∀ i, 0 ≤ Zbar i)
    (herror : ∀ i, |Z i - Zbar i| ≤ d i) (i : C) :
    |normalizedTarget σ g Z i - normalizedTarget σ g Zbar i| ≤
      comparisonTargetError σ Zbar d i := by
  have hp := pool_pos σ Z hσ hZ
  have hpb := pool_pos σ Zbar hσ hbar
  have hpl := comparisonPool_pos hσ Zbar d
  have hd : ∀ j, 0 ≤ d j := fun j ↦ (abs_nonneg _).trans (herror j)
  have hl : comparisonPool σ Zbar d ≤ pool σ Z := by
    dsimp only [comparisonPool, pool]
    apply add_le_add_right
    exact Finset.sum_le_sum fun j _ ↦ max_le (by linarith [(abs_le.mp (herror j)).1]) (hZ j)
  have hs : |pool σ Z - pool σ Zbar| ≤ ∑ j, d j := by
    calc
      |pool σ Z - pool σ Zbar| = |∑ j, (Z j - Zbar j)| := by
        congr 1
        simp only [pool, Finset.sum_sub_distrib]
        ring
      _ ≤ ∑ j, |Z j - Zbar j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, d j := Finset.sum_le_sum fun j _ ↦ herror j
  have hfrac : Z i / pool σ Z - Zbar i / pool σ Zbar =
      ((Z i - Zbar i) - Zbar i / pool σ Zbar * (pool σ Z - pool σ Zbar)) /
        pool σ Z := by
    field_simp
    ring
  have hshare : 0 ≤ Zbar i / pool σ Zbar := div_nonneg (hbar i) hpb.le
  have hnum : |(Z i - Zbar i) - Zbar i / pool σ Zbar * (pool σ Z - pool σ Zbar)| ≤
      d i + Zbar i / pool σ Zbar * ∑ j, d j := by
    calc
      _ ≤ |Z i - Zbar i| + |Zbar i / pool σ Zbar * (pool σ Z - pool σ Zbar)| := abs_sub _ _
      _ = |Z i - Zbar i| + Zbar i / pool σ Zbar * |pool σ Z - pool σ Zbar| := by
        rw [abs_mul, abs_of_nonneg hshare]
      _ ≤ _ := add_le_add (herror i) (mul_le_mul_of_nonneg_left hs hshare)
  have hn : 0 ≤ d i + Zbar i / pool σ Zbar * ∑ j, d j :=
    add_nonneg (hd i) (mul_nonneg hshare (Finset.sum_nonneg fun j _ ↦ hd j))
  unfold normalizedTarget comparisonTargetError
  calc
    _ ≤ |Z i / pool σ Z - g - (Zbar i / pool σ Zbar - g)| := abs_max_sub_max_le_abs _ _ _
    _ = |Z i / pool σ Z - Zbar i / pool σ Zbar| := by congr 1; ring
    _ ≤ (d i + Zbar i / pool σ Zbar * ∑ j, d j) / pool σ Z := by
      rw [hfrac, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right hnum hp.le
    _ ≤ _ := div_le_div_of_nonneg_left hn hpl hl

end
end MindFormal
