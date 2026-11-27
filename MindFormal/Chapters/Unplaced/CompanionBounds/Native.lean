/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.ReflectedBudgets
import MindFormal.Run.CompanionBounds.ClockCounts
import MindFormal.Run.CompanionBounds.Awareness
import MindTag

/-! Native consumers of the checked convolution, record-count and awareness
exports. Every experiment is the complete original experiment. -/

namespace MindFormal.CompanionBounds
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- 05.2.1: the full activity target convolution plus the discounted
original-row innovation and the run's own minimal floor push. -/
@[clause "05.2" 1]
theorem result_05_2_1 [Finite J] (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, IntervalIntegrable (targetPath E a i ω) volume 0 H ∧
      activityPath E a i ω H =
        Real.exp (-(E.observed.member a).activity.ν * H) * activityPath E a i ω 0 +
        ((E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..(H : ℝ),
          Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) * targetPath E a i ω s) +
        discountedVariation (E.observed.member a).activity.ν (innovationPath E a i ω) H +
        discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H := by
  filter_upwards [native_convolution E a i H hlo hup] with ω h
  exact ⟨h.1, by simpa only [expConv_eq] using h.2.1⟩

omit [Fintype J] in
/-- 05.2.2: the weighted actual minimal floor push is nonnegative. -/
@[clause "05.2" 2]
theorem result_05_2_2 [Finite J] (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ,
      0 ≤ discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H := by
  filter_upwards [native_convolution E a i H hlo hup] with ω h
  exact h.2.2

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- 05.3.7: the actual focus record on closed [0,H] obeys its rho cap. -/
@[clause "05.3" 7]
theorem result_05_3_7 (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) :
    (recordedIndices r H ω a true).Finite ∧
      (recordedIndices r H ω a true).ncard ≤ 1 + ⌊(H : ℝ) / (r.member a).pause true⌋₊ :=
  native_record_count r H ω a true

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- 05.3.8: the actual action record on closed [0,H] obeys its theta cap. -/
@[clause "05.3" 8]
theorem result_05_3_8 (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) :
    (recordedIndices r H ω a false).Finite ∧
      (recordedIndices r H ω a false).ncard ≤ 1 + ⌊(H : ℝ) / (r.member a).pause false⌋₊ :=
  native_record_count r H ω a false

/-- 11.1.3: every fixed positive bar is reached almost surely under every
globally continuing world at the printed positive constant activity row.
Arbitrarily late visits are stronger than the asserted eventual crossing. -/
@[clause "11.1" 3]
theorem result_11_1_3 (a : A) (i : Fin (N a)) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (α : ℝ) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0,
      s ≤ t ∧ α < GivenCompleteHistory.activity E.observed a t ω i :=
  native_constant_awareness E a i L hL hloading hlo hup α

end
end MindFormal.CompanionBounds
