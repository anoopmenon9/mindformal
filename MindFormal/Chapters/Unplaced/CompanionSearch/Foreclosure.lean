/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.CompanionSearch.Foreclosure

/-! The exact indefinite-holding support ceiling of the declared comparison. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory CompanionAttention

/-- 11.6.5, ORDER L869. For the declared noise-free held-support
comparison, an arbitrary bounded family of offered indefinitely holdable
complete target levels fails from a nonnegative subthreshold start exactly
when its supremum is at or below the awareness bar. Every switching input
in that family also stays strictly below the bar, including equality of the
ceiling and bar. Conversely an offered above-bar level has the strictly
positive finite R4 first root and the complete before/after crossing test.
Adjoining zero includes an empty family without changing a nonnegative
target family's ceiling. This is the held comparison, with admissible
holdability as printed; no noisy native foreclosure is asserted. -/
@[clause "11.6" 5]
theorem result_11_6_5 {ν z α : ℝ} (hν : 0 < ν) (hz0 : 0 ≤ z) (hz : z < α)
    (levels : Set ℝ) (hb : BddAbove levels) :
    ((∀ T ∈ levels, ∀ t : ℝ, 0 ≤ t → referenceActivity ν T z t < α) ↔
      sSup (insert 0 levels) ≤ α) ∧
    (sSup (insert 0 levels) ≤ α → ∀ (target : ℝ → ℝ) (t : ℝ), 0 ≤ t →
      IntervalIntegrable target volume 0 t →
      (∀ s ∈ Icc 0 t, target s ∈ levels) → expConv ν z target t < α) ∧
    (α < sSup (insert 0 levels) → ∃ T ∈ levels,
      0 < referenceLatency ν T z α ∧
      referenceActivity ν T z (referenceLatency ν T z α) = α ∧
      ∀ t : ℝ, α ≤ referenceActivity ν T z t ↔ referenceLatency ν T z α ≤ t) :=
  holdable_foreclosure hν hz0 hz levels hb

end
end MindFormal.CompanionSearch
