/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
set_option linter.style.header false

/-! Full-history conditioning at deterministic boundaries of an actual run. -/

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ℱ : Filtration ℝ≥0 mΩ)

/-- Condition at the prescribed boundaries, earliest boundary on the outside. -/
def throughCuts (f : Ω → ℝ) : List ℝ≥0 → Ω → ℝ
  | [] => f
  | t :: ts => μ[throughCuts f ts | ℱ t]

theorem throughCuts_mean (f : Ω → ℝ) (ts : List ℝ≥0) :
    ∫ ω, throughCuts μ ℱ f ts ω ∂μ = ∫ ω, f ω ∂μ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (∫ ω, (μ[throughCuts μ ℱ f ts | ℱ t]) ω ∂μ) = _
    rw [integral_condExp (ℱ.le t), ih]

theorem boundary_tower (f : Ω → ℝ) {s t : ℝ≥0} (h : s ≤ t) :
    μ[μ[f | ℱ t] | ℱ s] =ᵐ[μ] μ[f | ℱ s] :=
  condExp_condExp_of_le (ℱ.mono h) (ℱ.le t)

/-- At the first boundary the nested continuation is the conditional read given that boundary. -/
theorem throughCuts_at (f : Ω → ℝ) (s : ℝ≥0) (ts : List ℝ≥0) (hs : ∀ t ∈ ts, s ≤ t) :
    μ[throughCuts μ ℱ f ts | ℱ s] =ᵐ[μ] μ[f | ℱ s] := by
  induction ts with
  | nil => exact Filter.EventuallyEq.rfl
  | cons t ts ih =>
    exact (boundary_tower μ ℱ _ (hs t List.mem_cons_self)).trans
      (ih (fun u hu ↦ hs u (List.mem_cons_of_mem _ hu)))

theorem success_from_survival (D : Set Ω) (hD : MeasurableSet D) (t : ℝ≥0) :
    μ[D.indicator (1 : Ω → ℝ) | ℱ t] =ᵐ[μ]
      (1 : Ω → ℝ) - μ[Dᶜ.indicator (1 : Ω → ℝ) | ℱ t] := by
  have split : D.indicator (1 : Ω → ℝ) = (1 : Ω → ℝ) - Dᶜ.indicator 1 := by
    ext ω
    by_cases h : ω ∈ D <;> simp [Set.indicator, h]
  have h := condExp_sub (integrable_const (μ := μ) (1 : ℝ))
    ((integrable_const (μ := μ) (1 : ℝ)).indicator hD.compl) (ℱ t)
  rw [condExp_const (ℱ.le t)] at h
  rw [split]
  exact h

end
end MindFormal.A1626RecallRestart
