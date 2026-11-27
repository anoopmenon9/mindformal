/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.Rating

/-! The Boundary rating identity, with complete native III and original value innovations. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.17 Boundary rating identity, ORDER L866. In every complete
admitted native experiment with signed uncapped values and zero-only
activity reflection, each fixed horizon and signed rating weights
give the exact change of the difference of two value ratings: the
integral of their presence difference times the shared weighted signed
III response, plus their original weighted value innovations. Full
surprise, all changing writers, the world and both clocks remain live.
No rating direction, correctness or consistency follows from a relation
mark in this identity, and attention contributes no primary delivery. -/
@[clause "04.17" 5]
theorem result_04_17_5 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (τ : V a) (ℓ : Fin (n a) → ℝ) (s t : ℝ≥0),
      s ≤ t → t ≤ H →
      (nativeRating E a ω i τ ℓ t - nativeRating E a ω j τ ℓ t) -
        (nativeRating E a ω i τ ℓ s - nativeRating E a ω j τ ℓ s) =
      (∫ u in (s : ℝ)..(t : ℝ),
        (nativePresence E a ω i u.toNNReal - nativePresence E a ω j u.toNNReal) *
          nativeRatingResponse E a ω τ ℓ u.toNNReal) +
      ∑ b, ℓ b *
        ((innovation E k a (.inr (.inr (.inl (i, b, τ)))) ω t -
            innovation E k a (.inr (.inr (.inl (i, b, τ)))) ω s) -
          (innovation E k a (.inr (.inr (.inl (j, b, τ)))) ω t -
            innovation E k a (.inr (.inr (.inl (j, b, τ)))) ω s)) :=
  native_rating_identity E floor

end
end MindFormal.CompanionAttention
