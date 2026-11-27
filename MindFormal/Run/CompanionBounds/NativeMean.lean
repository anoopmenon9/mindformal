/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.ReflectedBudgets

/-! Center the actual discounted activity innovation from admission's bounded
physical loading rows. Off the common physical event only the raw coefficient
representative is clipped; original predictable rows and paths stay identical. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630NativeMargins
open CountableScopeRepair OriginalWindows
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- No desired centering premise: finite native admission supplies a common
square bound, which makes the stopped original innovations uniformly integrable. -/
theorem native_discounted_noise_mean [Finite J] (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Integrable (fun ω ↦ discountedVariation (E.observed.member a).activity.ν
      (innovationPath E a i ω) H) μ ∧
      (∫ ω, discountedVariation (E.observed.member a).activity.ν
        (innovationPath E a i ω) H ∂μ) = 0 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨K, hK⟩ := (E.admitted a).activity_amplitude_bounded
  have hb : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H,
      ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ |K| ^ 2 := by
    filter_upwards [E.observed.physical] with ω hp t _
    let z := (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
    have hz : z ∈ instanceArgumentDomain :=
      ⟨hp a t, E.observed.input_nonnegative t ω a,
        fun j ↦ E.observed.rawMode_binary t ω a j⟩
    have hn := (hK z hz i).trans (le_abs_self K)
    have he : (∑ j, activityLoading E a i (t, ω) j ^ 2) =
        ‖(E.admitted a).rows z (.inr (.inl i))‖ ^ 2 := by
      symm
      simp only [hilbertRow_norm_sq, tsum_fintype, (E.admitted a).coordinate,
        Real.norm_eq_abs, sq_abs, activityLoading, z]
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  let loading : ℝ≥0 × Ω → J → ℝ := fun z j ↦
    if (∑ j, activityLoading E a i z j ^ 2) ≤ |K| ^ 2 then activityLoading E a i z j else 0
  have hall : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ |K| ^ 2 := by
    intro ω t _
    dsimp only [loading]
    split_ifs with h
    · exact h
    · simpa only [zero_pow two_ne_zero, Finset.sum_const_zero] using sq_nonneg |K|
  let w (k : ℕ) : Window hB H (activityInnovation E a i) loading :=
    {activityWindow E a i H k with
      row_native := by
        filter_upwards [(activityWindow E a i H k).row_native, hb] with ω hn hb
        filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with t hn ht j
        rw [hn]
        simp only [loading, ite_eq_left (hb t ht)]
        rfl }
  have hc : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H := by
    change ∀ᵐ ω ∂μ, ∃ k, (activityWindow E a i H k).time ω = H
    exact activityWindow_covers E a i H
  have hh := bounded_damped_innovation_mean w hc (E.observed.member a).activity.ν_pos hall
  have he : (fun ω ↦ discountedVariation (E.observed.member a).activity.ν
      (innovationPath E a i ω) H) =
      dampedInnovation (E.observed.member a).activity.ν H (activityInnovation E a i) := by
    ext ω
    simp only [discountedVariation, innovationPath, dampedInnovation, activityInnovation,
      Real.toNNReal_coe]
  rw [he]
  exact hh

end
end MindFormal.CompanionBounds
