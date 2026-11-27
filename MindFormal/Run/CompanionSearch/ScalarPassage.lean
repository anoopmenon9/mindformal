/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A695LearningValue.SearchFloor

/-! Passage statements on the same globally continuing native experiment. -/

namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Every coordinate with a nonzero constant original loading becomes
raw-aware arbitrarily late, simultaneously for the finite content set.
The target, full learning, both native clocks and causal world remain live. -/
theorem native_all_eventual_awareness (a : A)
    (floor : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (uncapped : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (L : Fin (N a) → J → ℝ) (hL : ∀ i, 0 < loadNormSq (L i))
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j) :
    ∀ᵐ ω ∂μ, ∀ i : Fin (N a), ∀ s : ℝ≥0, ∃ t : ℝ≥0,
      s ≤ t ∧ (E.observed.member a).reads.awarenessBar ≤
        mindActivity (E.observed.path a t ω) i := by
  have hr := ae_all_iff.mpr fun i ↦ A695LearningValue.native_awareness_recurrent
    E a i (floor i) (uncapped i) (L i) (hL i) (hloading i)
    (max 1 (E.observed.member a).reads.awarenessBar) (lt_max_of_lt_left (by norm_num))
  filter_upwards [hr] with ω hr i s
  obtain ⟨k, hk, hx⟩ := hr i ⌈(s : ℝ)⌉₊
  refine ⟨k, ?_, (le_max_right _ _).trans hx⟩
  change (s : ℝ) ≤ (k : ℝ)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)

end
end MindFormal.CompanionSearch
