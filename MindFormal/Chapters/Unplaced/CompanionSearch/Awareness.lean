/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionSearch.ScalarPassage

/-! Constant positive activity loading on a globally continuing native run. -/

namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 11.6.6, ORDER L869. Every supplied globally continuing complete native
experiment with zero-only activity reflection and a nonzero constant original
loading row at every content makes all its finitely many contents raw-aware
almost surely, in fact arbitrarily late. All targets, signed II/III, D4,
native focus/action clocks and the causal world continue. No independence
between coordinates, successful crossing or future restart is supplied. This
does not assert recruitment, report, truth or a finite deterministic deadline. -/
@[clause "11.6" 6]
theorem result_11_6_6 (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Fin (N a) → J → ℝ) (hL : ∀ i, 0 < loadNormSq (L i))
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) :
    ∀ᵐ ω ∂μ, ∀ i : Fin (N a), ∀ s : ℝ≥0, ∃ t : ℝ≥0,
      s ≤ t ∧ (E.observed.member a).reads.awarenessBar ≤
        mindActivity (E.observed.path a t ω) i :=
  native_all_eventual_awareness E a floor uncapped L hL hloading

end
end MindFormal.CompanionSearch
