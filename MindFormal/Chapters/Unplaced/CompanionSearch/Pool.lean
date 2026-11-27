/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.CompanionSearch.Pool

/-! The retention comparison cannot enlarge the instantaneous pool ceiling. -/

namespace MindFormal.CompanionSearch
noncomputable section
open scoped BigOperators

/-- 05.20.3, ORDER L869. For every finite complete transformed-input vector
with positive pool floor and threshold, any set of positive targets has
total target less than 1 minus its cardinal threshold bill, and cardinality
strictly below 1/g. This applies before and after every value/input change;
no assumption on a maintenance policy or noise is needed. It bounds targets,
not the number of noisy positive or aware activity coordinates. -/
@[clause "05.20" 3]
theorem result_05_20_3 {C : Type*} [Fintype C] (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i) (S : Finset C)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (∑ i ∈ S, normalizedTarget σ g J i) < 1 - (S.card : ℝ) * g ∧
      (S.card : ℝ) < 1 / g :=
  ⟨positive_pool_ceiling σ g J hσ hJ S hS, positive_pool_card σ g J hσ hg hJ S hS⟩

end
end MindFormal.CompanionSearch
