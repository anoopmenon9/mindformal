/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A641Awareness.ScalarEnclosure

/-! Probe displacement from minimal reflection and carried D4 traces. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory

theorem expConv_constant_value {ν : ℝ} (hν : 0 < ν) (z c t : ℝ) :
    expConv ν z (fun _ ↦ c) t =
      Real.exp (-ν * t) * z + c * (1 - Real.exp (-ν * t)) := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have hh := expKernel_integral hν t
  rw [← hh]
  ring

/-- Actual D4 convolution, including arbitrary carried entering trace. -/
theorem trace_displacement {lam H t r₀ rstar R ε : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) (htH : t ≤ H) (hR : 0 ≤ R)
    (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R) (hentry : |r₀ - rstar| ≤ ε)
    (x : ℝ → ℝ) (hxi : IntervalIntegrable x volume 0 t)
    (hx : ∀ s ∈ Icc 0 t, 0 ≤ x s ∧ x s ≤ R) :
    |expConv lam r₀ x t - rstar| ≤ ε + min R (lam * R * H) := by
  have hlo := expConv_mono hlam ht (le_refl r₀) intervalIntegrable_const hxi
    (fun s hs ↦ (hx s hs).1)
  have hup := expConv_mono hlam ht (le_refl r₀) hxi intervalIntegrable_const
    (fun s hs ↦ (hx s hs).2)
  rw [expConv_constant_value hlam r₀ 0 t] at hlo
  rw [expConv_constant_value hlam r₀ R t] at hup
  have hE0 := (Real.exp_pos (-lam * t)).le
  have hE1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : |expConv lam r₀ x t - r₀| ≤ R * (1 - Real.exp (-lam * t)) := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hE1)]
  have hexp : 1 - Real.exp (-lam * t) ≤ lam * t := by
    linarith [Real.add_one_le_exp (-lam * t)]
  have hc : R * (1 - Real.exp (-lam * t)) ≤ min R (lam * R * H) := by
    apply le_min
    · nlinarith [mul_nonneg hR hE0]
    · have hh := mul_le_mul_of_nonneg_left hexp hR
      have htime := mul_le_mul_of_nonneg_left htH (mul_nonneg hlam.le hR)
      nlinarith
  have hh := norm_sub_le_norm_sub_add_norm_sub (expConv lam r₀ x t) r₀ rstar
  simp only [Real.norm_eq_abs] at hh
  linarith [hdiff.trans hc, hentry]

/-- Minimal zero reflection and the target range give the printed activity
displacement. The reference start is compared with the actual entering state. -/
theorem activity_displacement {H ν U ε b xstar : ℝ}
    (hH : 0 ≤ H) (hν : 0 < ν) (hU : 0 ≤ U) (hb : 0 ≤ b)
    (x w : C(HorizonTime H, ℝ)) (f T : ℝ → ℝ)
    (hd : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H, f s = ν * (T s - x s))
    (hentry : |x ⟨0, le_rfl, hH⟩ - xstar| ≤ ε)
    (hT : ∀ s : HorizonTime H, 0 ≤ T s ∧ T s ≤ U)
    (t : HorizonTime H)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - xstar| ≤ ε + max (xstar + ε) U * (1 - Real.exp (-ν * H)) + 2 * b := by
  let z := x ⟨0, le_rfl, hH⟩
  obtain ⟨lo, hlo, hld⟩ := A641Awareness.reference_dynamics hH hν
    (hd.nonnegative ⟨0, le_rfl, hH⟩) (fun _ ↦ 0) intervalIntegrable_const (by simp)
  obtain ⟨hi, hhi, hud⟩ := A641Awareness.reference_dynamics hH hν
    (hd.nonnegative ⟨0, le_rfl, hH⟩) (fun _ ↦ U) intervalIntegrable_const (by intro s _; exact hU)
  have hen := A641Awareness.ordered_scalar_enclosure hH hν.le x lo hi w f
    (fun s ↦ ν * (0 - expConv ν z (fun _ ↦ 0) s))
    (fun s ↦ ν * (U - expConv ν z (fun _ ↦ U) s)) T (fun _ ↦ 0) (fun _ ↦ U)
    hd hld hud hf (by intro s; rw [hlo]) (by intro s; rw [hhi])
    (by simp only [hlo, hhi, expConv_zero]; exact ⟨le_rfl, le_rfl⟩) hb t
    (fun s _ ↦ hT s) hw
  rw [hlo, hhi, expConv_constant_value hν z 0 t,
    expConv_constant_value hν z U t] at hen
  have hE0 := (Real.exp_pos (-ν * (t : ℝ))).le
  have hE1 : Real.exp (-ν * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [t.property.1])
  have hE : Real.exp (-ν * H) ≤ Real.exp (-ν * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [t.property.2]
  have hz0 : 0 ≤ z := hd.nonnegative _
  have hz : z ≤ xstar + ε := by linarith [(abs_le.mp hentry).2]
  have hm : z ≤ max (xstar + ε) U := hz.trans (le_max_left _ _)
  have hmu : U ≤ max (xstar + ε) U := le_max_right _ _
  have hmn : 0 ≤ max (xstar + ε) U := hU.trans hmu
  have hbnd : |x t - z| ≤ max (xstar + ε) U *
      (1 - Real.exp (-ν * (t : ℝ))) + 2 * b := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hE1)]
    · nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hE1),
        mul_nonneg (sub_nonneg.mpr hmu) (sub_nonneg.mpr hE1)]
  have hmH := mul_le_mul_of_nonneg_left (sub_le_sub_left hE 1) hmn
  have hh := norm_sub_le_norm_sub_add_norm_sub (x t) z xstar
  simp only [Real.norm_eq_abs] at hh
  linarith

end
end MindFormal.A716RecallConsumers
