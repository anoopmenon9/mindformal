/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1626RecallRestart.History
import MindFormal.Run.A760RecallComparison.Probe
set_option linter.style.header false

/-! The closed native awareness test and its probability after a history and delay. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A760RecallComparison
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {A J : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ)

/-- Equation (40) under the full filtration of the mind and world. -/
theorem actualKilledRecall (history delay : List ℝ≥0) :
    ∫ ω, throughCuts μ ℱ
      ((1 : Ω → ℝ) - μ[(probeHit E a i p ℓ α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p])
      (history ++ delay) ω ∂μ =
      μ.real (probeHit E a i p ℓ α) := by
  have hm := probeHit_measurable E a i p ℓ α
  rw [throughCuts_mean, ← integral_congr_ae (success_from_survival μ ℱ _ hm p),
    integral_condExp (ℱ.le p), integral_indicator_one hm]

theorem zeroLength : probeHit E a i p 0 α = {ω | α ≤ activity E.observed a p ω i} := by
  ext ω
  simp [probeHit]

/-- The test survives precisely while the actual target stays strictly below threshold,
including at its onset and endpoint. -/
theorem closed_survival : (probeHit E a i p ℓ α)ᶜ =
    {ω | ∀ s ≤ ℓ, activity E.observed a (p + s) ω i < α} := by
  ext ω
  simp [probeHit]

theorem zero_read :
    (1 : Ω → ℝ) - μ[(probeHit E a i p 0 α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p] =ᵐ[μ]
      {ω | α ≤ activity E.observed a p ω i}.indicator (1 : Ω → ℝ) := by
  have hA : MeasurableSet[ℱ p] {ω | α ≤ activity E.observed a p ω i} :=
    measurableSet_le measurable_const (activity_measurable_at E a i p)
  have h := (success_from_survival μ ℱ _ (probeHit_measurable E a i p 0 α) p).symm
  rw [zeroLength] at h ⊢
  exact h.trans (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le p)
    (stronglyMeasurable_const.indicator hA)
    ((integrable_const (1 : ℝ)).indicator (ℱ.le p _ hA))))

/-- The history and delay give the actual conditional hit probability at each earlier boundary. -/
theorem conditional_product (s : ℝ≥0) (history delay : List ℝ≥0) (hp : s ≤ p)
    (hs : ∀ t ∈ history ++ delay, s ≤ t) :
    μ[throughCuts μ ℱ ((1 : Ω → ℝ) -
      μ[(probeHit E a i p ℓ α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p]) (history ++ delay) | ℱ s]
      =ᵐ[μ] μ[(probeHit E a i p ℓ α).indicator (1 : Ω → ℝ) | ℱ s] :=
  (throughCuts_at μ ℱ _ s _ hs).trans ((condExp_congr_ae (m := ℱ s)
    (success_from_survival μ ℱ _ (probeHit_measurable E a i p ℓ α) p).symm).trans
    (boundary_tower μ ℱ _ hp))

/-- Full-history form of the cut identity and the chronological recall product. -/
structure FullHistory : Prop where
  cut : ∀ (t : ℝ≥0) (f : Ω → ℝ), Integrable f μ → ∀ F, MeasurableSet[ℱ t] F →
    ∫ ω in F, (μ[f | ℱ t]) ω ∂μ = ∫ ω in F, f ω ∂μ
  tower : ∀ (f : Ω → ℝ) (s t : ℝ≥0), s ≤ t → μ[μ[f | ℱ t] | ℱ s] =ᵐ[μ] μ[f | ℱ s]
  survival : (probeHit E a i p ℓ α)ᶜ = {ω | ∀ s ≤ ℓ, activity E.observed a (p + s) ω i < α}
  test : μ[(probeHit E a i p ℓ α).indicator (1 : Ω → ℝ) | ℱ p] =ᵐ[μ]
    (1 : Ω → ℝ) - μ[(probeHit E a i p ℓ α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p]
  onset : probeHit E a i p 0 α = {ω | α ≤ activity E.observed a p ω i}
  onset_read : (1 : Ω → ℝ) - μ[(probeHit E a i p 0 α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p] =ᵐ[μ]
    {ω | α ≤ activity E.observed a p ω i}.indicator (1 : Ω → ℝ)
  conditional : ∀ (s : ℝ≥0) (history delay : List ℝ≥0), s ≤ p →
    (∀ t ∈ history ++ delay, s ≤ t) →
    μ[throughCuts μ ℱ ((1 : Ω → ℝ) -
      μ[(probeHit E a i p ℓ α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p]) (history ++ delay) | ℱ s]
      =ᵐ[μ] μ[(probeHit E a i p ℓ α).indicator (1 : Ω → ℝ) | ℱ s]
  product : ∀ history delay : List ℝ≥0,
    ∫ ω, throughCuts μ ℱ
      ((1 : Ω → ℝ) - μ[(probeHit E a i p ℓ α)ᶜ.indicator (1 : Ω → ℝ) | ℱ p])
      (history ++ delay) ω ∂μ = μ.real (probeHit E a i p ℓ α)

theorem full_history : FullHistory E a i p ℓ α :=
  ⟨fun t _ hf _ hF ↦ setIntegral_condExp (ℱ.le t) hf hF,
    fun f _ _ h ↦ boundary_tower μ ℱ f h, closed_survival E a i p ℓ α,
    success_from_survival μ ℱ _ (probeHit_measurable E a i p ℓ α) p,
    zeroLength E a i p α, zero_read E a i p α, conditional_product E a i p ℓ α,
    actualKilledRecall E a i p ℓ α⟩

end
end MindFormal.A1626RecallRestart
