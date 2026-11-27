/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AwarenessBudget
import Mathlib.Algebra.Order.Floor.Defs

/-! Whole-pool budgets for arbitrary finite sets of strictly positive targets.
The support vector is the complete instantaneous vector, including all live
returns. These estimates concern targets, rather than noisy activities. -/

namespace MindFormal.CompanionBounds
noncomputable section
open scoped BigOperators
open SupportRead

variable {C : Type*} [Fintype C]

/-- The strict budget spends one cutoff for each positive target. -/
theorem positive_target_sum (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i)
    (S : Finset C) (hne : S.Nonempty)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (∑ i ∈ S, normalizedTarget σ g J i) < 1 - (S.card : ℝ) * g ∧
      1 - (S.card : ℝ) * g ≤ 1 - g := by
  have hp := pool_pos σ J hσ hJ
  have he (i : C) (hi : i ∈ S) :
      normalizedTarget σ g J i = J i / pool σ J - g := by
    unfold normalizedTarget at *
    have hh := hS i hi
    rw [lt_max_iff] at hh
    exact max_eq_left (hh.resolve_right (lt_irrefl 0)).le
  have hshare : (∑ i ∈ S, J i / pool σ J) < 1 := by
    calc
      (∑ i ∈ S, J i / pool σ J) ≤ ∑ i, J i / pool σ J := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro i _ _
        exact div_nonneg (hJ i) hp.le
      _ < 1 := by
        rw [← Finset.sum_div, div_lt_one hp]
        unfold pool
        linarith
  constructor
  · rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib]
    simpa using sub_lt_sub_right hshare ((S.card : ℝ) * g)
  · have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
    nlinarith

/-- Integer form of the strict inverse-cutoff bound, including exact integers. -/
theorem positive_target_count (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i)
    (S : Finset C) (hne : S.Nonempty)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (S.card : ℤ) ≤ ⌈1 / g⌉ - 1 := by
  have hs := (positive_target_sum σ g J hσ hg hJ S hne hS).1
  have hsum : 0 ≤ ∑ i ∈ S, normalizedTarget σ g J i :=
    Finset.sum_nonneg fun i hi ↦ (hS i hi).le
  have hc : (S.card : ℝ) < 1 / g := (lt_div_iff₀ hg).mpr (by linarith)
  have hi : (S.card : ℤ) < ⌈1 / g⌉ := Int.lt_ceil.mpr (by simpa using hc)
  omega

/-- All targets together spend at most one share minus one cutoff. -/
theorem total_target_le (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hg1 : g ≤ 1) (hJ : ∀ i, 0 ≤ J i) :
    (∑ i, normalizedTarget σ g J i) ≤ 1 - g := by
  classical
  let S := Finset.univ.filter fun i ↦ 0 < normalizedTarget σ g J i
  have he : (∑ i, normalizedTarget σ g J i) =
      ∑ i ∈ S, normalizedTarget σ g J i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hn : ¬ 0 < normalizedTarget σ g J i := by simpa [S] using hi
    exact le_antisymm (le_of_not_gt hn) (le_max_right _ _)
  rw [he]
  by_cases hn : S.Nonempty
  · exact ((positive_target_sum σ g J hσ hg hJ S hn
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)).1.le).trans
      (positive_target_sum σ g J hσ hg hJ S hn
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    linarith

end
end MindFormal.CompanionBounds
