/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.HeldFlow
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! The full held spectrum: structural cubic and every value eigenvalue. -/

namespace MindFormal.CompanionAttention
noncomputable section
open scoped BigOperators

theorem full_block_characteristic {n : ℕ} (f b c lam k h ℓ : ℝ) (d : Fin n → ℝ)
    (z : ℂ) :
    ((Matrix.fromBlocks (heldJacobian f b c lam k h ℓ) 0 0 (Matrix.diagonal d)).map
      (fun x : ℝ ↦ (x : ℂ))).charpoly.eval z =
      stabilityCubic (heldA₂ f lam ℓ) (heldA₁ f b c lam k ℓ) (heldA₀ f b c lam k h ℓ) z *
        ∏ j, (z - (d j : ℂ)) := by
  rw [Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ Complex.ofReal_zero, Matrix.diagonal_map Complex.ofReal_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.eval_mul, Matrix.charpoly_diagonal,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  rw [Matrix.eval_charpoly]
  simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using
    held_characteristic f b c lam k h ℓ z

theorem full_block_stable {n : ℕ} {f b c lam k h ℓ : ℝ} (d : Fin n → ℝ)
    (hfb : b < f) (hb : 0 < b) (hc : 0 < c) (hlam : 0 < lam)
    (hk : k < 0) (hh : 0 < h) (hℓ : 0 < ℓ)
    (h₀ : 0 < heldA₀ f b c lam k h ℓ) (hd : ∀ j, d j < 0) :
    ∀ z : ℂ,
      Module.End.HasEigenvalue
        (((Matrix.fromBlocks (heldJacobian f b c lam k h ℓ) 0 0 (Matrix.diagonal d)).map
          (fun x : ℝ ↦ (x : ℂ))).toLin') z → z.re < 0 := by
  intro z hz
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hz
  change _ = 0 at hz
  rw [full_block_characteristic] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · obtain ⟨h₂, h₁, hgap⟩ := held_coefficients_positive hfb hb hc hlam hk hh hℓ
    exact cubic_stable h₂ h₁ h₀ hgap hz
  · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    have he : z = (d j : ℂ) := sub_eq_zero.mp hj
    simpa only [he, Complex.ofReal_re] using hd j

theorem full_block_positive_eigenvalue {n : ℕ} {f b c lam k h ℓ : ℝ}
    (d : Fin n → ℝ) (hfb : b < f) (hb : 0 < b) (hc : 0 < c)
    (hlam : 0 < lam) (hk : k < 0) (hh : 0 < h) (hℓ : 0 < ℓ)
    (h₀ : heldA₀ f b c lam k h ℓ < 0) :
    ∃ r : ℝ, 0 < r ∧
      Module.End.HasEigenvalue
        (((Matrix.fromBlocks (heldJacobian f b c lam k h ℓ) 0 0 (Matrix.diagonal d)).map
          (fun x : ℝ ↦ (x : ℂ))).toLin') (r : ℂ) := by
  obtain ⟨h₂, h₁, _⟩ := held_coefficients_positive hfb hb hc hlam hk hh hℓ
  obtain ⟨r, hr, he⟩ := cubic_positive_root h₂.le h₁.le h₀
  refine ⟨r, hr, ?_⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  change _ = 0
  rw [full_block_characteristic, he, zero_mul]

def heldWPrime {n} (P : HeldParameters n) (s : ℝ) : ℝ :=
  (P.β ^ 2 - (1 - P.β) ^ 2 * P.a) / (P.β + (1 - P.β) * s) ^ 2

theorem held_feedback_identity {n} (P : HeldParameters n) {s w : ℝ}
    (hd : P.β + (1 - P.β) * s ≠ 0)
    (hw : w = ((1 - P.β) * P.a + P.β * s) / (P.β + (1 - P.β) * s)) :
    -P.m * (1 - P.β) * P.a + P.m * ((1 - P.β) * (P.a - w * s) + P.β * s) =
      (P.m * s * (P.β + (1 - P.β) * s)) * heldWPrime P s := by
  rw [hw]
  unfold heldWPrime
  field_simp
  ring

end
end MindFormal.CompanionAttention
