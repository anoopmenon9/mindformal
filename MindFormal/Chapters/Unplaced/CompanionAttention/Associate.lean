/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionAttention.Associate

/-! The full associate input, common pool and finite time lower bound. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 04.17.4, ORDER L866. On a complete admitted native experiment with
the ordinary zero-only activity floor, a positive lower bound for the
receiver's full transmitted input and an upper bound for every other
content's common pool, throughout the finite interval, give the displayed
exponential activity lower bound minus four original-innovation budgets.
The printed duration inequality therefore gives the associate's rise.
Both clocks, the causal world and all writers remain the experiment's;
no conclusion follows from the sign of a link without these budgets. -/
@[clause "04.17" 4]
theorem result_04_17_4_L866 (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ Jlo Splus b : ℝ, 0 < Jlo →
      (∀ s ∈ Icc (0 : ℝ) H,
        Jlo ≤ GivenCompleteHistory.support E.observed a s.toNNReal ω i ∧
        (E.observed.member a).activity.σ +
          ∑ j ∈ Finset.univ.erase i,
            GivenCompleteHistory.support E.observed a s.toNNReal ω j ≤ Splus) →
      (∀ s ∈ Icc (0 : ℝ) H, |innovationPath E a i ω s| ≤ b) →
      Real.exp (-(E.observed.member a).activity.ν * H) * activityPath E a i ω 0 +
        max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0 *
          (1 - Real.exp (-(E.observed.member a).activity.ν * H)) - 4 * b ≤
        activityPath E a i ω H :=
  native_associate_lower E a i H hlo hup

end
end MindFormal.CompanionAttention
