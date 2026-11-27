/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AwarenessBudget

/-! Instantaneous complete-pool comparisons for retention. -/

namespace MindFormal.CompanionSearch
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- The positive targets spend less than one minus their threshold bill.
All transformed inputs, including contents outside S, remain in the pool. -/
theorem positive_pool_ceiling (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i) (S : Finset C)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (∑ i ∈ S, normalizedTarget σ g J i) < 1 - (S.card : ℝ) * g := by
  classical
  have hp := pool_pos σ J hσ hJ
  have he (i) (hi : i ∈ S) : normalizedTarget σ g J i = J i / pool σ J - g := by
    have h := hS i hi
    unfold normalizedTarget at *
    exact max_eq_left (by rcases lt_max_iff.mp h with h | h <;> linarith)
  have hs : (∑ i ∈ S, J i / pool σ J) < 1 := by
    calc
      _ ≤ ∑ i, J i / pool σ J := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun i _ _ ↦ div_nonneg (hJ i) hp.le)
      _ < 1 := by rw [← Finset.sum_div, div_lt_one hp]; dsimp [pool]; linarith
  have ht : (∑ i ∈ S, normalizedTarget σ g J i) =
      (∑ i ∈ S, J i / pool σ J) - (S.card : ℝ) * g := by
    simp_rw [Finset.sum_congr rfl he]
    rw [Finset.sum_sub_distrib]
    simp
  linarith

/-- Positive g gives the same strict cardinal ceiling for every input vector. -/
theorem positive_pool_card (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i) (S : Finset C)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) : (S.card : ℝ) < 1 / g := by
  have h := positive_pool_ceiling σ g J hσ hJ S hS
  have hn : 0 ≤ ∑ i ∈ S, normalizedTarget σ g J i :=
    Finset.sum_nonneg (fun i _ ↦ le_max_right _ _)
  apply (lt_div_iff₀ hg).mpr
  linarith

end
end MindFormal.CompanionSearch
