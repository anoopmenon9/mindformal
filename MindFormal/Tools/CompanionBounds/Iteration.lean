/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-! Iteration of an explicitly supplied distance contraction. This comparison
does not assert contraction of the native physical state or its records. -/

namespace MindFormal.CompanionBounds

/-- The same iteration lemma applies to coupled-state distance and to a
supplied distribution-distance contraction, with their distinct meanings. -/
theorem iterate_distance {S : Type*} (d : S → S → ℝ) (F : S → S) {r : ℝ}
    (hr : 0 ≤ r) (hF : ∀ x y, d (F x) (F y) ≤ r * d x y)
    (n : ℕ) (x y : S) :
    d (F^[n] x) (F^[n] y) ≤ r ^ n * d x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      d (F (F^[n] x)) (F (F^[n] y)) ≤ r * d (F^[n] x) (F^[n] y) := hF _ _
      _ ≤ r * (r ^ n * d x y) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (n + 1) * d x y := by rw [pow_succ]; ring

end MindFormal.CompanionBounds
