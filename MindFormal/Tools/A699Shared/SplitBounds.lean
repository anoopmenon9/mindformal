import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option linter.style.header false

namespace MindFormal.A699Shared
open scoped BigOperators

/-- Verified lower and upper scalar marginal bounds can be substituted
into the dependence-free split bound. This does not supply or assume the
native race conclusion: that is proved separately by event inclusion. -/
theorem split_bound_substitution {n : ℕ} (slow lower ε p : ℝ)
    (fast upper : Fin n → ℝ) (hl : lower ≤ slow) (hu : ∀ j, fast j ≤ upper j)
    (hb : max 0 (slow - ∑ j, fast j - ε) ≤ p) :
    max 0 (lower - ∑ j, upper j - ε) ≤ p := by
  apply le_trans (max_le_max_left 0 _) hb
  exact sub_le_sub_right (sub_le_sub hl (Finset.sum_le_sum fun j _ ↦ hu j)) ε

/-- Optimizing any nonempty family of verified split-time bounds preserves
the bound. The set of closed-horizon split times is nonempty, even at H=0. -/
theorem split_bound_sup {ι : Type*} [Nonempty ι] (f : ι → ℝ) (p : ℝ)
    (hb : ∀ i, f i ≤ p) : (⨆ i, f i) ≤ p := ciSup_le hb

end MindFormal.A699Shared
