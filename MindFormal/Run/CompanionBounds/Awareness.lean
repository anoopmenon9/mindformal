/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A699Shared.ContinuingAwareness
import MindFormal.Tools.LoadedBrownian

/-! Raw awareness in every supplied globally continuing native experiment.
The complete world, writers, two records and original correlated sources stay live. -/

namespace MindFormal.CompanionBounds
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Positive constant activity loading gives arbitrarily late visits above
any fixed finite bar, from the actual finite nonnegative entering state. -/
theorem native_constant_awareness
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0,
      s ≤ t ∧ α < GivenCompleteHistory.activity E.observed a t ω i := by
  apply A699Shared.native_continuing_awareness E a i (Real.sqrt_pos.mpr hL) _ hlo hup α
  apply Filter.Eventually.of_forall
  intro ω t
  simp only [hloading, tsum_fintype]
  exact (Real.sq_sqrt hL.le).symm

end
end MindFormal.CompanionBounds
