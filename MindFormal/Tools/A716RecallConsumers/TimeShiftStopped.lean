/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftIntegral

/-! Increment identities also cover an original localization that ends
before probe entry. Such a translated window has zero elapsed duration. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open scoped NNReal

variable {F : Type*} [AddCommGroup F]

theorem elapsed_stopped_increment (f : ℝ≥0 → F) (s H τ : ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ H) :
    f (s + min t (min H (τ - s))) - f s =
      f (min (s + t) τ) - f (min s τ) := by
  rw [← min_assoc, min_eq_left ht]
  by_cases hs : s ≤ τ
  · rw [min_comm t, elapsed_min hs t, min_eq_left hs]
    rw [min_comm τ]
  · have hτ : τ ≤ s := le_of_not_ge hs
    rw [tsub_eq_zero_of_le hτ, min_eq_right (show 0 ≤ t from bot_le), add_zero,
      min_eq_right (hτ.trans le_self_add), min_eq_right hτ, sub_self, sub_self]

end
end MindFormal.A716RecallConsumers
