/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.PairedBounds
import MindTag

/-! The two endpoint signs in S4. The exact paired native variation
identity supplies the moving loss kernel and full state correction.
The original difference innovation is charged once after integration by
parts; there is no future-dependent stochastic-integral multiplier. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- This estimate is valid on arbitrary native histories, so includes all
paired actual examinations of the same admitted functions. All other
relations, activities, traces, values, world inputs and clocks remain live. -/
@[clause "04.30" 1]
theorem result_04_30_1_L866 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k K a (H : ℝ≥0) i j γ d q₀ mplus Aplus b,
      PairedBudget E F k K a H ω i j γ d q₀ mplus Aplus b →
      (∀ s ∈ Icc (0 : ℝ) H, d ≤ pairLowLearning F a ω i j s) →
      (∀ s ∈ Icc (0 : ℝ) H, -q₀ ≤ pairCorrection E F a ω i j s) →
      (γ * d - mplus * q₀) * relaxationTime Aplus H - 2 * b ≤
        relationPath E a ω i j H - relationPath F a ω i j H ∧
      (2 * b < (γ * d - mplus * q₀) * relaxationTime Aplus H →
        relationPath F a ω i j H < relationPath E a ω i j H) := by
  filter_upwards [native_pair_positive E F floorE floorF]
    with ω he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  have hh := he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  exact ⟨hh, fun hsize ↦ by linarith⟩

/-- 04.30.2, ORDER L866. On two complete native histories with equal
initial link and the printed S2--S4 full-state, gain-gap, loss and
original difference-innovation bounds, negative complete low-gain
learning and the upper state-correction bound give the reversed S4
endpoint estimate. A positive margin exceeding twice the original
noise budget makes the higher-gain link strictly smaller. The proof
derives the full paired variation identity; it does not assume the
endpoint ordering or remove any moving writer, world or native clock. -/
@[clause "04.30" 2]
theorem result_04_30_2_L866 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k K a (H : ℝ≥0) i j γ d q₀ mplus Aplus b,
      PairedBudget E F k K a H ω i j γ d q₀ mplus Aplus b →
      (∀ s ∈ Icc (0 : ℝ) H, pairLowLearning F a ω i j s ≤ -d) →
      (∀ s ∈ Icc (0 : ℝ) H, pairCorrection E F a ω i j s ≤ q₀) →
      relationPath E a ω i j H - relationPath F a ω i j H ≤
        -(γ * d - mplus * q₀) * relaxationTime Aplus H + 2 * b ∧
      (2 * b < (γ * d - mplus * q₀) * relaxationTime Aplus H →
        relationPath E a ω i j H < relationPath F a ω i j H) := by
  filter_upwards [native_pair_negative E F floorE floorF]
    with ω he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  have hh := he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  exact ⟨hh, fun hsize ↦ by linarith⟩

end
end MindFormal.CompanionAttention
