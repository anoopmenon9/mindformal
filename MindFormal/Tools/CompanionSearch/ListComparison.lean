/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The closed twelve-position preparation comparison, equation (24.5). -/
namespace MindFormal.CompanionSearch
noncomputable section
open scoped BigOperators

def listComparison (K : ℝ) (l u : Fin 12 → ℝ) (p : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ j, min 1 (max 0 ((K * p - l j) / (u j - l j)))

theorem listComparison_monotone (K : ℝ) (l u : Fin 12 → ℝ)
    (hK : 0 ≤ K) (hlu : ∀ j, l j < u j) : Monotone (listComparison K l u) := by
  intro p p' hpp
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 12)
  apply Finset.sum_le_sum
  intro j _
  apply min_le_min le_rfl
  apply max_le_max le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left hpp hK) _)
    (sub_pos.mpr (hlu j)).le

end
end MindFormal.CompanionSearch
