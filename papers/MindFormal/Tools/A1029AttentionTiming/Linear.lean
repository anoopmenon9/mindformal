/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.ReceiptTiming.IntegralGronwall
set_option linter.style.header false

/-! Paper 2, attention timing: two facts about I's linear part used by (4). A continuous solution
of `E(r) = c ∫₀^r E` vanishes, and the exponential average splits over a difference of forcings. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory

/-- A continuous `E` with `E(r) = c ∫₀^r E` on `[0, H]` vanishes there. -/
theorem linear_zero {H c : ℝ} (hH : 0 ≤ H) {E : ℝ → ℝ} (hE : ContinuousOn E (Icc 0 H))
    (heq : ∀ r ∈ Icc 0 H, E r = c * ∫ u in (0 : ℝ)..r, E u) : ∀ r ∈ Icc 0 H, E r = 0 := by
  let P : ℝ → ℝ := fun r ↦ (projIcc 0 H hH r : ℝ)
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  let F : ℝ → ℝ := fun r ↦ E (P r)
  have hPm : ∀ r, P r ∈ Icc 0 H := fun r ↦ (projIcc 0 H hH r).2
  have hF : Continuous F := hE.comp_continuous hP hPm
  have hFE : ∀ r ∈ Icc 0 H, F r = E r := fun r hr ↦ by
    simp only [F, P, projIcc_of_mem hH hr]
  have hint : ∀ r ∈ Icc 0 H, (∫ u in (0 : ℝ)..r, F u) = ∫ u in (0 : ℝ)..r, E u := by
    intro r hr
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hr.1] at hu
    exact hFE u ⟨hu.1, hu.2.trans hr.2⟩
  have hg := ReceiptTiming.integral_gronwall hH (fun _ ↦ |c|) (fun r ↦ |F r|) continuous_const
    hF.abs (fun _ _ ↦ abs_nonneg c) (A := 0) (fun r hr ↦ by
      rw [zero_add, hFE r hr, heq r hr, abs_mul, ← hint r hr,
        intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs hr.1) (abs_nonneg c))
  intro r hr
  have := hg r hr
  rw [zero_mul, hFE r hr] at this
  exact abs_nonpos_iff.mp this

/-- The exponential average splits over a difference of forcings. -/
theorem expConv_sub_forcing {ν x₀ r : ℝ} {A B : ℝ → ℝ} (hA : IntervalIntegrable A volume 0 r)
    (hB : IntervalIntegrable B volume 0 r) :
    expConv ν x₀ (fun u ↦ A u - B u) r = expConv ν x₀ A r - expConv ν 0 B r := by
  unfold expConv
  have hA' : IntervalIntegrable (fun w ↦ Real.exp (ν * w) * A w) volume 0 r :=
    hA.continuousOn_mul (by fun_prop)
  have hB' : IntervalIntegrable (fun w ↦ Real.exp (ν * w) * B w) volume 0 r :=
    hB.continuousOn_mul (by fun_prop)
  have : (∫ w in (0 : ℝ)..r, Real.exp (ν * w) * (A w - B w)) =
      (∫ w in (0 : ℝ)..r, Real.exp (ν * w) * A w) - ∫ w in (0 : ℝ)..r, Real.exp (ν * w) * B w := by
    rw [← intervalIntegral.integral_sub hA' hB']
    congr 1; funext w; ring
  rw [this]
  ring

end
end MindFormal.A1029AttentionTiming
