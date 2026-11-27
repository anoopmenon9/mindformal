/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.ReflectedBudgets
import MindFormal.Tools.CompanionBounds.Pulse

/-! Cancellation for two actual histories with matched initial activity
and matched original innovation convolutions. The physical pushes are free
to differ. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The coefficient is exactly the printed residual pulse coefficient. -/
def pulseBound (ν u h t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ν / 2 * Real.exp (-ν * (t - u - h)) * (1 - Real.exp (-ν * h)) *
    ∫ s in u..(u + h), |f s|

/-- The actual paired activity convolution retains precisely the paired
weighted minimal pushes. No equality of drivers or of future targets is used. -/
theorem native_pulse_residual (a : A) (i : Fin (N a)) (H : ℝ≥0) (u h : ℝ)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (ht : u + h ≤ H)
    (hν : (F.observed.member a).activity.ν = (E.observed.member a).activity.ν)
    (hloE : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupE : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloF : (F.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupF : (F.normal.range a).upper (.inr (.inl i)) = none)
    (hstart : ∀ᵐ ω ∂μ, activityPath E a i ω 0 = activityPath F a i ω 0)
    (hnoise : ∀ᵐ ω ∂μ, discountedVariation (E.observed.member a).activity.ν
      (innovationPath E a i ω) H = discountedVariation (E.observed.member a).activity.ν
        (innovationPath F a i ω) H)
    (hzero : ∀ᵐ ω ∂μ, (∫ s in u..(u + h),
      targetPath E a i ω s - targetPath F a i ω s) = 0)
    (hsupp : ∀ᵐ ω ∂μ, ∀ s ∈ Icc (0 : ℝ) H, s ∉ Icc u (u + h) →
      targetPath E a i ω s - targetPath F a i ω s = 0) :
    ∀ᵐ ω ∂μ, |(activityPath E a i ω H - activityPath F a i ω H) -
      (discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H -
        discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H)| ≤
      pulseBound (E.observed.member a).activity.ν u h H
        (fun s ↦ targetPath E a i ω s - targetPath F a i ω s) := by
  filter_upwards [native_convolution E a i H hloE hupE,
    native_convolution F a i H hloF hupF, hstart, hnoise, hzero, hsupp]
      with ω he hf hs hn hz hp
  have hi := he.1.sub hf.1
  have hi' := hi.mono_set (show uIcc u (u + h) ⊆ uIcc (0 : ℝ) H by
    rw [uIcc_of_le (by linarith : u ≤ u + h), uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc hu ht)
  have hw : ContinuousOn (fun s ↦ Real.exp (-(E.observed.member a).activity.ν *
      ((H : ℝ) - s))) (Icc (0 : ℝ) H) := by fun_prop
  have hr := pulse_restrict hu hh ht _ hi hp _ hw
  have hb := zero_area_pulse (t := (H : ℝ)) (E.observed.member a).activity.ν_pos hh _ hi' hz
  have heq : (activityPath E a i ω H - activityPath F a i ω H) -
      (discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H -
        discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H) =
      (E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..(H : ℝ),
        Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) *
          (targetPath E a i ω s - targetPath F a i ω s) := by
    rw [he.2.1, hf.2.1, hν, hs, hn, expConv_eq, expConv_eq]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      (he.1.continuousOn_mul (by rw [uIcc_of_le H.coe_nonneg]; fun_prop))
      (hf.1.continuousOn_mul (by rw [uIcc_of_le H.coe_nonneg]; fun_prop))]
    ring
  rw [heq, hr]
  exact hb

end
end MindFormal.CompanionBounds
