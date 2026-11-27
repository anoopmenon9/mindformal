/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Ch04.ExposureClock
import MindFormal.Run.A1029AttentionTiming.Clock
import MindFormal.Run.WritingVariation
set_option linter.style.header false

/-! Paper 2, attention timing, §6: value wear with other thoughts present. III for a content in
the identity-response class is the one-content wear equation forced by everything the one-content
case drops: the primary delivery and every other content's prediction. The integrating factor
`e^{−ηC²/2}` then gives (16)–(17) with that forcing priced, on the actual run. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- (16)–(17), the analytic step: a scalar `v = v(0) + ∫(ηp(ṗ − p/τ)v + F) + ξ` whose presence
`p ∈ [0, p₊]` has derivative `ṗ` and whose transformed innovation `N = ∫ e^{−ηp²/2} dξ` stays within
`b` obeys `|v(t)| ≤ e^{η(p₊² − p(0)²)/2}|v(0)| e^{−(η/τ)∫p²} + e^{ηp₊²/2}(∫|F| + 2b)`. -/
theorem value_wear_bound {η τ t pp b : ℝ} (hη : 0 < η) (hτ : 0 < τ) (ht : 0 ≤ t)
    (p pd v ξ F : ℝ → ℝ) (hp : Continuous p) (hpd : Continuous pd)
    (hderiv : ∀ s, 0 < s → HasDerivAt p (pd s) s) (hv : Continuous v) (hξ : Continuous ξ)
    (hF : IntervalIntegrable F volume 0 t)
    (heq : ∀ s ∈ Icc 0 t,
      v s = v 0 + (∫ u in (0 : ℝ)..s, (η * p u * (pd u - p u / τ) * v u + F u)) + ξ s)
    (hp0 : ∀ s ∈ Icc 0 t, 0 ≤ p s) (hpp : ∀ s ∈ Icc 0 t, p s ≤ pp)
    (hN : ∀ s ∈ Icc 0 t, |valueInnovation η p pd ξ s| ≤ b) :
    |v t| ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) * |v 0| *
        Real.exp (-(η / τ) * ∫ s in (0 : ℝ)..t, p s ^ 2) +
      Real.exp (η * pp ^ 2 / 2) * ((∫ s in (0 : ℝ)..t, |F s|) + 2 * b) := by
  set μ : ℝ → ℝ := fun s ↦ -(η * p s * (pd s - p s / τ)) with hμ
  have hμc : Continuous μ := ((continuous_const.mul hp).mul (hpd.sub (hp.div_const τ))).neg
  have hlv := linear_variation (W0 := v 0) ht v ξ μ F (hμc.intervalIntegrable _ _) hF hv hξ
    (fun s hs ↦ by
      rw [heq s hs]
      congr 2
      apply intervalIntegral.integral_congr
      intro u _
      simp only [hμ]
      ring)
  rw [value_innovation_identity p pd ξ hp hpd hderiv hξ ht] at hlv
  set M : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, μ u with hM
  set P := ∫ u in (0 : ℝ)..t, p u ^ 2 with hP
  set E : ℝ → ℝ := fun s ↦ Real.exp (η / τ * ∫ u in (0 : ℝ)..s, p u ^ 2) with hE
  set Ep : ℝ → ℝ := fun s ↦ η / τ * p s ^ 2 * E s with hEp
  set Nn : ℝ → ℝ := fun s ↦ valueInnovation η p pd ξ s with hNn
  set c0 := Real.exp (η * p 0 ^ 2 / 2) with hc0
  have hb : 0 ≤ b := (abs_nonneg _).trans (hN 0 ⟨le_rfl, ht⟩)
  have hMx (s : ℝ) (hs : 0 ≤ s) : M s = -(η * (p s ^ 2 - p 0 ^ 2) / 2) +
      η / τ * ∫ u in (0 : ℝ)..s, p u ^ 2 :=
    presence_exponent (η := η) (τ := τ) p pd hp hpd hderiv hs
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun u ↦
    (hμc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  -- the forcing term
  have hPmono (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ u in (0 : ℝ)..s, p u ^ 2) ≤ ∫ u in (0 : ℝ)..t, p u ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hp.pow 2).intervalIntegrable (μ := volume) 0 s)
      ((hp.pow 2).intervalIntegrable (μ := volume) s t)
    have hnn : 0 ≤ ∫ u in s..t, p u ^ 2 :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ sq_nonneg _
    simp only [Pi.pow_apply] at hsplit
    linarith
  have hpt := hpp t ⟨ht, le_rfl⟩
  have hpt0 := hp0 t ⟨ht, le_rfl⟩
  have hsq : p t ^ 2 ≤ pp ^ 2 := by nlinarith
  have hkernel (s : ℝ) (hs : s ∈ Icc 0 t) :
      Real.exp (-M t) * Real.exp (M s) ≤ Real.exp (η * pp ^ 2 / 2) := by
    rw [← Real.exp_add, hMx s hs.1, hMx t ht]
    apply Real.exp_le_exp.mpr
    have := hPmono s hs
    have h1 : η / τ * (∫ u in (0 : ℝ)..s, p u ^ 2) ≤ η / τ * ∫ u in (0 : ℝ)..t, p u ^ 2 :=
      mul_le_mul_of_nonneg_left this (div_pos hη hτ).le
    nlinarith [sq_nonneg (p s)]
  have hforce : |Real.exp (-M t) * ∫ s in (0 : ℝ)..t, Real.exp (M s) * F s| ≤
      Real.exp (η * pp ^ 2 / 2) * ∫ s in (0 : ℝ)..t, |F s| := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    apply intervalIntegral.integral_mono_on ht
    · exact ((hF.continuousOn_mul (Real.continuous_exp.comp hMc).continuousOn).const_mul _).abs
    · exact (hF.abs.const_mul _)
    · intro s hs
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_right (hkernel s hs) (abs_nonneg _)
  -- the noise term, as in the one-content bound
  have hEd (u : ℝ) : HasDerivAt E (Ep u) u := by
    have := (((hp.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul (η / τ)).exp
    convert this using 1
    simp only [hEp, hE, Pi.pow_apply]
    ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun u ↦ (hEd u).continuousAt
  have hEpc : Continuous Ep := (continuous_const.mul (hp.pow 2)).mul hEc
  have hEp0 (u : ℝ) : 0 ≤ Ep u :=
    mul_nonneg (mul_nonneg (div_pos hη hτ).le (sq_nonneg _)) (Real.exp_pos _).le
  have hintEp : ∫ s in (0 : ℝ)..t, Ep s = E t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hEd u)
      (hEpc.intervalIntegrable _ _)]
    simp [hE]
  have hNmeas : Continuous Nn := by
    have hgc : Continuous (fun s ↦ Real.exp (-(η * p s ^ 2 / 2))) :=
      Real.continuous_exp.comp ((continuous_const.mul (hp.pow 2)).div_const _).neg
    have hHc : Continuous (fun s ↦ ∫ u in (0 : ℝ)..s,
        η * p u * pd u * Real.exp (-(η * p u ^ 2 / 2)) * ξ u) :=
      continuous_iff_continuousAt.mpr fun u ↦ (((((continuous_const.mul hp).mul hpd).mul
        hgc).mul hξ).integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    exact (hgc.mul hξ).add hHc
  have hnoise : |E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s| ≤ 2 * b * E t := by
    have h2 : |∫ s in (0 : ℝ)..t, Ep s * Nn s| ≤ ∫ s in (0 : ℝ)..t, Ep s * b := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
        (intervalIntegral.integral_mono_on ht ((hEpc.mul hNmeas).abs.intervalIntegrable _ _)
          ((hEpc.mul continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hEp0 s)]
      exact mul_le_mul_of_nonneg_left (hN s hs) (hEp0 s)
    rw [intervalIntegral.integral_mul_const, hintEp] at h2
    have h1 : |E t * Nn t| ≤ E t * b := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hN t ⟨ht, le_rfl⟩) (Real.exp_pos _).le
    have h3 := abs_sub (E t * Nn t) (∫ s in (0 : ℝ)..t, Ep s * Nn s)
    have : (E t - 1) * b ≤ E t * b := by nlinarith
    linarith
  have hexp1 : Real.exp (-M t) = Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) *
      Real.exp (-(η / τ) * P) := by
    rw [← Real.exp_add, hMx t ht]; congr 1; ring
  have hexp2 : Real.exp (-M t) * c0 * E t = Real.exp (η * p t ^ 2 / 2) := by
    rw [hexp1]
    simp only [hc0, hE, ← Real.exp_add]
    congr 1
    ring
  have hA : Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hB : Real.exp (η * p t ^ 2 / 2) ≤ Real.exp (η * pp ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  change v t = Real.exp (-M t) * (v 0 + (∫ s in (0 : ℝ)..t, Real.exp (M s) * F s) +
    c0 * (E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s)) at hlv
  rw [hlv, mul_add, mul_add]
  have hterm1 : |Real.exp (-M t) * v 0| ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) * |v 0| *
      Real.exp (-(η / τ) * P) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp1]
    have he := Real.exp_pos (-(η / τ) * P)
    calc Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) * Real.exp (-(η / τ) * P) * |v 0|
        = Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) * (|v 0| * Real.exp (-(η / τ) * P)) := by ring
      _ ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) * (|v 0| * Real.exp (-(η / τ) * P)) :=
          mul_le_mul_of_nonneg_right hA (mul_nonneg (abs_nonneg _) he.le)
      _ = _ := by ring
  have hterm3 : |Real.exp (-M t) * (c0 * (E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s))| ≤
      Real.exp (η * pp ^ 2 / 2) * (2 * b) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-M t) * (c0 * |E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s|)
        ≤ Real.exp (-M t) * (c0 * (2 * b * E t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnoise (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 2 * b * (Real.exp (-M t) * c0 * E t) := by ring
      _ = 2 * b * Real.exp (η * p t ^ 2 / 2) := by rw [hexp2]
      _ ≤ Real.exp (η * pp ^ 2 / 2) * (2 * b) := by nlinarith
  calc |Real.exp (-M t) * v 0 + Real.exp (-M t) * (∫ s in (0 : ℝ)..t, Real.exp (M s) * F s) +
        Real.exp (-M t) * (c0 * (E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s))|
      ≤ |Real.exp (-M t) * v 0| + |Real.exp (-M t) * (∫ s in (0 : ℝ)..t, Real.exp (M s) * F s)| +
        |Real.exp (-M t) * (c0 * (E t * Nn t - ∫ s in (0 : ℝ)..t, Ep s * Nn s))| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by nlinarith [hterm1, hforce, hterm3]

end
end MindFormal.A1029AttentionTiming
