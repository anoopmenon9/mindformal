/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.ReflectedBudgets
import MindFormal.Equations.CompanionAttention.PoolLower
import MindFormal.Tools.CompanionAttention.ActivityLower

/-! Associate rise from its complete native input and pool budgets. -/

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

theorem native_associate_lower (a : A) (i : Fin (N a)) (H : ℝ≥0)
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
        activityPath E a i ω H := by
  filter_upwards [native_convolution E a i H hlo hup,
    CalibrationTransfer.native_geometry E a H] with ω hc hG Jlo Splus b hJlo hb hn
  obtain ⟨G⟩ := hG
  have hwc : ContinuousOn (innovationPath E a i ω) (Icc (0 : ℝ) H) := by
    apply (G.noise (.inr (.inl i))).IccExtend H.coe_nonneg |>.continuous.continuousOn.congr
    intro s hs
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ hs]
    exact (G.noise_actual _ ⟨s, hs⟩).symm
  have hT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H) :
      max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0 ≤
        targetPath E a i ω s := by
    exact full_pool_lower _ _ _ i (E.observed.member a).activity.σ_pos
      (fun _ ↦ (E.observed.member a).transform.nonneg _) hJlo (hb s hs).1 (hb s hs).2
  have hL := expConv_constant_lower (x₀ := activityPath E a i ω 0)
    (E.observed.member a).activity.ν_pos H.coe_nonneg hc.1 hT
  have hN := abs_le.mp (discountedVariation_abs (E.observed.member a).activity.ν_pos
    H.coe_nonneg _ hwc hn)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hn 0 ⟨le_rfl, H.coe_nonneg⟩)
  linarith [hc.2.1, hc.2.2, hN.1]

end
end MindFormal.CompanionAttention
