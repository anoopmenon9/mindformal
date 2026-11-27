/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The cubic test used for the full activity/trace/relation block of 04.12.
No stochastic stability or infinite-time noise claim is part of this test. -/

namespace MindFormal.CompanionAttention

open Set

/-- The characteristic cubic, with the three coefficients ordered as in
04.12 (4)--(6). -/
def stabilityCubic (a₂ a₁ a₀ : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀

theorem cubic_stable {a₂ a₁ a₀ : ℝ} (h₂ : 0 < a₂) (h₁ : 0 < a₁)
    (h₀ : 0 < a₀) (hgap : a₀ < a₂ * a₁) {z : ℂ}
    (hz : stabilityCubic a₂ a₁ a₀ z = 0) : z.re < 0 := by
  by_contra hn
  have hu : 0 ≤ z.re := le_of_not_gt hn
  have hr : z.re ^ 3 - 3 * z.re * z.im ^ 2 +
      a₂ * (z.re ^ 2 - z.im ^ 2) + a₁ * z.re + a₀ = 0 := by
    have hh := congrArg Complex.re hz
    simp only [stabilityCubic, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hh
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im] at hh
    nlinarith [hh]
  have hi : z.im * (3 * z.re ^ 2 - z.im ^ 2 + 2 * a₂ * z.re + a₁) = 0 := by
    have hh := congrArg Complex.im hz
    simp only [stabilityCubic, pow_succ, pow_zero, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_im] at hh
    nlinarith [hh]
  by_cases hv : z.im = 0
  · simp only [hv] at hr
    have hp : 0 ≤ z.re ^ 3 + a₂ * z.re ^ 2 + a₁ * z.re := by positivity
    linarith
  · have hv₂ : z.im ^ 2 = 3 * z.re ^ 2 + 2 * a₂ * z.re + a₁ := by
      have hh := (mul_eq_zero.mp hi).resolve_left hv
      linarith
    rw [hv₂] at hr
    have hp : 0 ≤ 2 * z.re * (4 * z.re ^ 2 + 4 * a₂ * z.re + a₁ + a₂ ^ 2) :=
      by positivity
    nlinarith [hr]

theorem cubic_positive_root {a₂ a₁ a₀ : ℝ} (h₂ : 0 ≤ a₂) (h₁ : 0 ≤ a₁)
    (h₀ : a₀ < 0) :
    ∃ r : ℝ, 0 < r ∧ stabilityCubic a₂ a₁ a₀ r = 0 := by
  let R : ℝ := 1 - a₀
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀
  have hR : 1 < R := by dsimp [R]; linarith
  have hR₂ : 1 < R ^ 2 := by nlinarith
  have hR₃ : R < R ^ 3 := by nlinarith
  have hp₂ : 0 ≤ a₂ * R ^ 2 := mul_nonneg h₂ (sq_nonneg _)
  have hp₁ : 0 ≤ a₁ * R := mul_nonneg h₁ (by linarith)
  have hfR : 0 < f R := by dsimp [f, R] at *; nlinarith
  have hf0 : f 0 < 0 := by simpa [f] using h₀
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ R by linarith)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f 0) (f R) from ⟨hf0.le, hfR.le⟩)
  have hpos : 0 < r := by
    by_contra hn
    have : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    subst r
    linarith
  refine ⟨r, hpos, ?_⟩
  dsimp only [f] at he
  unfold stabilityCubic
  exact_mod_cast he

end MindFormal.CompanionAttention
