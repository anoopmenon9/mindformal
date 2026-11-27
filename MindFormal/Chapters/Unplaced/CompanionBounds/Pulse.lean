/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.Pulse
import MindTag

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

/-- 05.2.3: For two complete native histories with the same relaxation rate,
matched initial activity and matched original discounted innovation, a target
difference supported in [a,a+h] with zero integral gives the exact nu/2 weighted
L1 bound on the activity difference minus its actual weighted floor-push
difference. The target difference is computed from the full native pools,
writers, traces, clocks and causal worlds; it is not a raw-input-area premise. -/
@[clause "05.2" 3]
theorem result_05_2_3 (a : A) (i : Fin (N a)) (H : ℝ≥0) (u h : ℝ)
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
        (fun s ↦ targetPath E a i ω s - targetPath F a i ω s) :=
  native_pulse_residual E F a i H u h hu hh ht hν hloE hupE hloF hupF hstart hnoise hzero hsupp

/-- 05.2.4: Under the same full native two-history target-pulse hypotheses,
the actual activity difference is bounded by the stated zero-area pulse
allowance plus the absolute difference of the actual discounted minimal
floor pushes. If the weighted pushes match, the bound reduces to the pulse
allowance itself. Matching original noise alone does not remove the push term. -/
@[clause "05.2" 4]
theorem result_05_2_4 (a : A) (i : Fin (N a)) (H : ℝ≥0) (u h : ℝ)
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
    ∀ᵐ ω ∂μ,
      |activityPath E a i ω H - activityPath F a i ω H| ≤
        pulseBound (E.observed.member a).activity.ν u h H
          (fun s ↦ targetPath E a i ω s - targetPath F a i ω s) +
        |discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H -
          discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H| ∧
      (discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H =
        discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H →
        |activityPath E a i ω H - activityPath F a i ω H| ≤
          pulseBound (E.observed.member a).activity.ν u h H
            (fun s ↦ targetPath E a i ω s - targetPath F a i ω s)) := by
  filter_upwards [native_pulse_residual E F a i H u h hu hh ht hν
    hloE hupE hloF hupF hstart hnoise hzero hsupp] with ω hb
  constructor
  · have hh := abs_add_le
      ((activityPath E a i ω H - activityPath F a i ω H) -
        (discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H -
          discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H))
      (discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H -
          discountedVariation (E.observed.member a).activity.ν (pushPath F a i ω) H)
    rw [sub_add_cancel] at hh
    linarith [hh]
  · intro hp
    simpa only [hp, sub_self, sub_zero] using hb

end
end MindFormal.CompanionBounds
