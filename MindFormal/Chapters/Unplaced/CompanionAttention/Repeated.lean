/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.Repeated

/-! Repeated actual examination, exact count and joined native pulse exposure. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.29.3, ORDER L866. Given the printed initial native examination
and the separate V4 awareness, score and every aware-rival margin at
each own refractory release, the literal IV search selects the same
content at all those releases. Its exact count is one plus floor of
the remaining horizon divided by its pause, every rival count is zero,
and its joined actual half-open pulse has total exposure H minus t0.
The release hypotheses are conditional on the previous literal records;
those future records and pulses are proved, not supplied as an itinerary. -/
@[clause "04.29" 3]
theorem result_04_29_3_L866 (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ t₀ : ℝ,
      ((nativeClock E a H ω true).search 0).event = some (t₀, i) →
      (E.observed.pulseRemaining a ω i : ℝ) ≤ t₀ →
      (∀ m : ℕ, 0 < m → t₀ + (m : ℝ) * (E.observed.member a).pause true ≤ H →
        (∀ k < m, ((nativeClock E a H ω true).search k).event =
          some (t₀ + (k : ℝ) * (E.observed.member a).pause true, i)) →
        (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) i ∧
        (E.observed.member a).reads.attentionBar ≤ nativeScore E a ω i
          (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ∧
        ∀ j, j ≠ i → (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal ω) j →
          nativeScore E a ω j
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal <
          nativeScore E a ω i
            (t₀ + (m : ℝ) * (E.observed.member a).pause true).toNNReal) →
      (∀ m : ℕ, t₀ + (m : ℝ) * (E.observed.member a).pause true ≤ H →
        ((nativeClock E a H ω true).search m).event =
          some (t₀ + (m : ℝ) * (E.observed.member a).pause true, i)) ∧
      nativeSelectionCount E a H ω i =
        1 + ⌊((H : ℝ) - t₀) / (E.observed.member a).pause true⌋₊ ∧
      (∀ j, j ≠ i → nativeSelectionCount E a H ω j = 0) ∧
      (∫ t in t₀..(H : ℝ), E.observed.rawMode t.toNNReal ω a i) = (H : ℝ) - t₀ :=
  native_repeated_examination E a H i

end
end MindFormal.CompanionAttention
