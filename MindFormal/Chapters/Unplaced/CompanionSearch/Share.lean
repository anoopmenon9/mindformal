/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.CompanionSearch.Share

/-! Exact competitor loss with the complete pool and clipping. -/
namespace MindFormal.CompanionSearch
noncomputable section

/-- 05.20.2, ORDER L869. In the complete finite transformed-input pool, a
nonnegative increase at one numerator lowers every unchanged competitor's
clipped target. When the new competitor target is positive, its exact loss
is -d J_j/[P(P+d)] and is strict for d>0. No value sensitivity of D or
attentional event is inferred from an unverified value change. -/
@[clause "05.20" 2]
theorem result_05_20_2 {C : Type*} [Fintype C] [DecidableEq C]
    (σ g : ℝ) (J : C → ℝ) (h : C) (d : ℝ)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hJ : ∀ i, 0 ≤ J i) (hd : 0 ≤ d) (j : C) (hj : j ≠ h) :
    let J' := fun i ↦ J i + if i = h then d else 0
    normalizedTarget σ g J' j ≤ normalizedTarget σ g J j ∧
    (0 < normalizedTarget σ g J' j →
      normalizedTarget σ g J' j - normalizedTarget σ g J j =
        -d * J j / (pool σ J * (pool σ J + d))) ∧
    (0 < d → 0 < normalizedTarget σ g J' j →
      normalizedTarget σ g J' j < normalizedTarget σ g J j) :=
  single_input_competitor σ g J h d hσ hg hJ hd j hj

end
end MindFormal.CompanionSearch
