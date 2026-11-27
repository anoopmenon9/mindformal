/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory

def dampedAmplification (ν L t : ℝ) : ℝ :=
  if L = 1 then 1 + ν * t else (L * Real.exp (ν * (L - 1) * t) - 1) / (L - 1)

/-- Closed form of the resolvent of the retained decaying convolution,
including its removable case at feedback constant one. -/
theorem damped_gronwall (A ν L t : ℝ) (hν : 0 < ν) :
    gronwallBound A (ν * (L - 1)) (ν * A) t = A * dampedAmplification ν L t := by
  by_cases hL : L = 1
  · subst L
    simp only [dampedAmplification, ↓reduceIte, sub_self, mul_zero, gronwallBound_K0]
    ring
  · have hn : ν * (L - 1) ≠ 0 := mul_ne_zero hν.ne' (sub_ne_zero.mpr hL)
    rw [gronwallBound_of_K_ne_0 hn]
    simp only [dampedAmplification, hL, ↓reduceIte]
    field_simp [hν.ne', sub_ne_zero.mpr hL]
    ring

/-- (9) from the actual scalar convolution inequality. The error may be
any continuous nonnegative path; it need not itself be differentiable.
In particular no successful native corridor is a premise of this lemma. -/
theorem damped_convolution_bound {H A ν L : ℝ}
    (hν : 0 < ν) (hL : 0 ≤ L) (D : ℝ → ℝ) (hD : Continuous D)
    (ineq : ∀ t ∈ Icc 0 H, D t ≤ A + ν * L * Real.exp (-ν * t) *
      ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * D s) :
    ∀ t ∈ Icc 0 H, D t ≤ A * dampedAmplification ν L t := by
  let I := fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * D s
  have hi : Continuous (fun s : ℝ ↦ Real.exp (ν * s) * D s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hD
  have hdI (t : ℝ) : HasDerivAt I (Real.exp (ν * t) * D t) t :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  let F := fun t : ℝ ↦ A + ν * L * Real.exp (-ν * t) * I t
  have hdF (t : ℝ) : HasDerivAt F (ν * L * D t - ν * (F t - A)) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s))
        (-ν * Real.exp (-ν * t)) t := by
      simpa only [id, mul_one, mul_comm] using (((hasDerivAt_id t).const_mul (-ν)).exp)
    convert ((he.const_mul (ν * L)).mul (hdI t)).const_add A using 1
    dsimp only [F]
    have hex : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    linear_combination -(ν * L * D t) * hex
  have hbound : ∀ t ∈ Icc 0 H, F t ≤
      gronwallBound A (ν * (L - 1)) (ν * A) t := by
    have hg := le_gronwallBound_of_liminf_deriv_right_le
      (fun t _ ↦ (hdF t).continuousAt.continuousWithinAt)
      (fun t _ r hr ↦ (hdF t).hasDerivWithinAt.liminf_right_slope_le hr)
      (show F 0 ≤ A by simp [F, I])
      (fun t ht ↦ show ν * L * D t - ν * (F t - A) ≤
        ν * (L - 1) * F t + ν * A from by
        have hd := ineq t ⟨ht.1, ht.2.le⟩
        change D t ≤ F t at hd
        nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hν.le hL)])
    simpa only [sub_zero] using hg
  intro t ht
  exact (ineq t ht).trans ((hbound t ht).trans_eq (damped_gronwall A ν L t hν))

/-- The contraction premise gives a horizon-independent amplification
factor. This bounds the finite-time certificate, not the noisy path at
all times on one probability event. -/
theorem damped_contractive {ν L t : ℝ} (hL : 0 ≤ L) (hLt : L < 1) :
    dampedAmplification ν L t ≤ 1 / (1 - L) := by
  have hn : L - 1 < 0 := by linarith
  have he : 0 < Real.exp (ν * (L - 1) * t) := Real.exp_pos _
  simp only [dampedAmplification, ne_of_lt hLt, ↓reduceIte]
  apply (div_le_iff_of_neg hn).mpr
  have hr : 1 / (1 - L) * (L - 1) = -1 := by
    field_simp [(sub_pos.mpr hLt).ne']
    ring
  rw [hr]
  nlinarith

theorem dampedAmplification_mono {ν L : ℝ} (hν : 0 ≤ ν) (hL : 0 ≤ L) :
    Monotone (dampedAmplification ν L) := by
  have hd (t : ℝ) : HasDerivAt (dampedAmplification ν L)
      (ν * L * Real.exp (ν * (L - 1) * t)) t := by
    by_cases hL1 : L = 1
    · subst L
      have he : dampedAmplification ν 1 = fun x ↦ 1 + ν * x := by
        funext x
        simp only [dampedAmplification, ↓reduceIte]
      rw [he]
      simpa only [sub_self, mul_zero, zero_mul, Real.exp_zero, mul_one, id]
        using ((hasDerivAt_id t).const_mul ν).const_add 1
    · have he : dampedAmplification ν L =
          fun x ↦ (L * Real.exp (ν * (L - 1) * x) - 1) / (L - 1) := by
        funext x
        simp only [dampedAmplification, hL1, ↓reduceIte]
      rw [he]
      apply ((((hasDerivAt_id t).const_mul (ν * (L - 1))).exp.const_mul L).sub_const 1
        |>.div_const (L - 1)).congr_deriv
      dsimp only [id]
      field_simp [sub_ne_zero.mpr hL1]
  apply monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  positivity

end
end MindFormal.A946ScalarBridge
