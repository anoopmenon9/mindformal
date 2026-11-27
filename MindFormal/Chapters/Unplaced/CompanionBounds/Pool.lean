/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.CompanionBounds.Pool
import MindTag

/-! The two whole positive-target budget clauses. The full support vector is
arbitrary: no state, return, writer, gain or pool contribution is held fixed. -/

namespace MindFormal.CompanionBounds
noncomputable section
open scoped BigOperators

/-- 05.3.1: every nonempty finite set of positive targets has strict budget
1-mg, at most 1-g. The pool is over all contents, not only this subset. -/
@[clause "05.3" 1]
theorem result_05_3_1 {C : Type*} [Fintype C] (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i)
    (S : Finset C) (hne : S.Nonempty)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (∑ i ∈ S, normalizedTarget σ g J i) < 1 - (S.card : ℝ) * g ∧
      1 - (S.card : ℝ) * g ≤ 1 - g :=
  positive_target_sum σ g J hσ hg hJ S hne hS

/-- 05.3.2: the integer ceiling handles an integral inverse cutoff strictly;
this bounds positive targets, not pathwise noisy aware contents. -/
@[clause "05.3" 2]
theorem result_05_3_2 {C : Type*} [Fintype C] (σ g : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hJ : ∀ i, 0 ≤ J i)
    (S : Finset C) (hne : S.Nonempty)
    (hS : ∀ i ∈ S, 0 < normalizedTarget σ g J i) :
    (S.card : ℤ) ≤ ⌈1 / g⌉ - 1 :=
  positive_target_count σ g J hσ hg hJ S hne hS

end
end MindFormal.CompanionBounds
