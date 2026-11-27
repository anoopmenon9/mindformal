/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Tools.CompanionSearch.ListComparison

/-! The closed twelve-position preparation comparison. -/
namespace MindFormal.CompanionSearch
noncomputable section

/-- 05.24.1, ORDER L869. For the twelve-position balanced comparison
preparations uniform on [l_j,u_j], equation (24.5)'s closed recall proportion
is nondecreasing in assigned points whenever the acquired attended credit
coefficient K is nonnegative. Clipping at both distribution endpoints is
retained, so plateaus are allowed. This is the named comparison, not an
unpriced claim about actual spoken recalls or adjacent sample frequencies. -/
@[clause "05.24" 1]
theorem result_05_24_1 (K : ℝ) (l u : Fin 12 → ℝ)
    (hK : 0 ≤ K) (hlu : ∀ j, l j < u j) : Monotone (listComparison K l u) :=
  listComparison_monotone K l u hK hlu

end
end MindFormal.CompanionSearch
