/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.Expectations
import MindFormal.Run.CompanionBounds.NativeMean
import MindFormal.Tools.CompanionBounds.CountBudget
import MindTag

/-! Native first-moment and above-bar count consumers. The explicit
moment conditions are the printed moment-valid (or stopped) regime. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- 05.3.3: On a complete native experiment with zero-only activity reflection,
the full pool's expected activity is at most its exponentially discounted
entering expectation, the single normalized target budget, and its actual
expected discounted floor push. Initial, terminal and push first moments are
integrable. Original innovation centering follows from finite native admission;
it is proved, not supplied as a desired moment conclusion. -/
@[clause "05.3" 3]
theorem result_05_3_3 [Finite J] (a : A) (H : ℝ≥0)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (hstart : Integrable (fun ω ↦ ∑ i, activityPath E a i ω 0) μ)
    (hend : Integrable (fun ω ↦ ∑ i, activityPath E a i ω H) μ)
    (hpush : Integrable (fun ω ↦ ∑ i, discountedVariation
      (E.observed.member a).activity.ν (pushPath E a i ω) H) μ) :
    (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, ∑ i, activityPath E a i ω 0 ∂μ) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      ∫ ω, ∑ i, discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H ∂μ :=
  native_expected_budget E a H hlo hup hstart hend
    (fun i ↦ native_discounted_noise_mean E a i H) hpush

/-- 05.3.4: For a complete native experiment whose original activity loading
rows are constant, including zero rows, integrable initial and terminal pool
activities satisfy the explicit budget with sum of row norms times
sqrt((1-exp(-2*nu*H))/(pi*nu)). The full endogenous target, both native clocks,
causal world and original source dependence are retained; no estimated push or
independence between target and future noise is assumed. -/
@[clause "05.3" 4]
theorem result_05_3_4 (a : A) (H : ℝ≥0)
    (L : Fin (N a) → J → ℝ)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j)
    (hstart : Integrable (fun ω ↦ ∑ i, activityPath E a i ω 0) μ)
    (hend : Integrable (fun ω ↦ ∑ i, activityPath E a i ω H) μ) :
    (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, ∑ i, activityPath E a i ω 0 ∂μ) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      (∑ i, Real.sqrt (loadNormSq (L i))) *
        Real.sqrt ((1 - Real.exp (-2 * (E.observed.member a).activity.ν * H)) /
          (Real.pi * (E.observed.member a).activity.ν)) :=
  native_constant_expected_budget E a H L hlo hup hloading hstart hend

omit [Fintype J] in
/-- 05.3.5: any valid upper bound on the full native pool gives the
expected number of its actual activities above the positive bar. -/
@[clause "05.3" 5]
theorem result_05_3_5 (a : A) (H : ℝ≥0) {α U : ℝ} (hα : 0 < α)
    (hi : ∀ i, Integrable (fun ω ↦ activityPath E a i ω H) μ)
    (hU : (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤ U) :
    (∫ ω, numberAbove (fun i ω ↦ activityPath E a i ω H) α ω ∂μ) ≤
      min (N a : ℝ) (U / α) := by
  simpa only [Fintype.card_fin] using expected_count_le
    (fun i ω ↦ activityPath E a i ω H) hα
    (fun i ↦ native_activity_measurable E a i H) hi (native_activity_nonnegative E a H) hU

omit [Fintype J] in
/-- 05.3.6: the same actual count has its Markov tail cap. Coordinate
independence is not a premise. -/
@[clause "05.3" 6]
theorem result_05_3_6 (a : A) (H : ℝ≥0) {α U : ℝ} (hα : 0 < α)
    (hi : ∀ i, Integrable (fun ω ↦ activityPath E a i ω H) μ)
    (hU : (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤ U) (m : ℕ) (hm : 1 ≤ m) :
    μ.real {ω | (m : ℝ) ≤ numberAbove (fun i ω ↦ activityPath E a i ω H) α ω} ≤
      min 1 (U / ((m : ℝ) * α)) :=
  count_tail_le (fun i ω ↦ activityPath E a i ω H) hα
    (fun i ↦ native_activity_measurable E a i H) hi (native_activity_nonnegative E a H) hU m hm

end
end MindFormal.CompanionBounds
