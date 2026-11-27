/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.Comparison

/-! The psychometric probability of the literal report act. The native
sign comparison is established before the exceptional set is charged. -/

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

structure LiveComparison (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (d KH KL : ℝ) (zH zL : Ω → ℝ) (e₀ dT b : ℝ) (G : Set Ω) (ε : ℝ) : Prop where
  floor : ∀ l, l = i ∨ l = j → (E.normal.range a).lower (.inr (.inl l)) = some 0
  uncapped : ∀ l, l = i ∨ l = j → (E.normal.range a).upper (.inr (.inl l)) = none
  initial_error_nonnegative : 0 ≤ e₀
  target_error_nonnegative : 0 ≤ dT
  noise_nonnegative : 0 ≤ b
  measurable : MeasurableSet G
  probability : 1 - ε ≤ μ.real G
  budget : ∀ ω ∈ G, ComparisonBudget E a H ω i j d KH KL (zH ω) (zL ω) e₀ dT b

theorem native_psychometric_bound (a : A) (H : ℝ≥0) (i j : Fin (N a))
    (d KH KL q : ℝ) (zH zL Z : Ω → ℝ) (e₀ dT b ε prep : ℝ) (G : Set Ω)
    (C : LiveComparison E a H i j d KH KL zH zL e₀ dT b G ε)
    (hprep : 0 < prep) (hZ : UniformBias (μ := μ) Z prep)
    (hz : ∀ ω, zH ω - zL ω = Z ω) (hq : KH - KL = q) :
    |μ.real (heavierResponses E a H i) -
      clip01 (1 / 2 + (1 - Real.exp (-(E.observed.member a).activity.ν * d)) * q /
        (2 * prep * Real.exp (-(E.observed.member a).activity.ν * d)))| ≤
      ε + (e₀ + 4 * b + dT) / (prep * Real.exp (-(E.observed.member a).activity.ν * d)) := by
  apply uniform_response_bound hprep (Real.exp_pos _) (by
    linarith [C.initial_error_nonnegative, C.target_error_nonnegative,
      C.noise_nonnegative]) hZ C.measurable C.probability
  filter_upwards [native_comparison_sign E a H i j C.floor C.uncapped] with ω he hω
  simpa only [hz ω, hq] using he d KH KL (zH ω) (zL ω) e₀ dT b (C.budget ω hω)

end
end MindFormal.CompanionAttention
