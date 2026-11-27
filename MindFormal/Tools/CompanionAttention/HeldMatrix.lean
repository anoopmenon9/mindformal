/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.Stability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The full three-coordinate characteristic calculation in 04.12. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Matrix

def heldJacobian (f b c lam k h ℓ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-f, b, c; lam, -lam, 0; k, h, -ℓ]

def heldA₂ (f lam ℓ : ℝ) : ℝ := f + lam + ℓ
def heldA₁ (f b c lam k ℓ : ℝ) : ℝ := lam * (f - b) + (f + lam) * ℓ - c * k
def heldA₀ (f b c lam k h ℓ : ℝ) : ℝ := lam * (ℓ * (f - b) - c * (k + h))

theorem held_characteristic (f b c lam k h ℓ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (heldJacobian f b c lam k h ℓ).map
      (fun x : ℝ ↦ (x : ℂ))).det =
      stabilityCubic (heldA₂ f lam ℓ) (heldA₁ f b c lam k ℓ) (heldA₀ f b c lam k h ℓ) z := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, heldJacobian, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [stabilityCubic, heldA₂, heldA₁, heldA₀]
  ring

theorem held_gap_identity (f b c lam k h ℓ : ℝ) :
    heldA₂ f lam ℓ * heldA₁ f b c lam k ℓ - heldA₀ f b c lam k h ℓ =
      (f + lam) * lam * (f - b) + (f + lam) * (f + lam + ℓ) * ℓ -
        c * k * (f + ℓ) + c * lam * h := by
  unfold heldA₂ heldA₁ heldA₀
  ring

theorem held_coefficients_positive {f b c lam k h ℓ : ℝ}
    (hfb : b < f) (hb : 0 < b) (hc : 0 < c) (hlam : 0 < lam)
    (hk : k < 0) (hh : 0 < h) (hℓ : 0 < ℓ) :
    0 < heldA₂ f lam ℓ ∧ 0 < heldA₁ f b c lam k ℓ ∧
      heldA₀ f b c lam k h ℓ < heldA₂ f lam ℓ * heldA₁ f b c lam k ℓ := by
  have hf : 0 < f := hb.trans hfb
  have hd : 0 < f - b := sub_pos.mpr hfb
  have hck : 0 < -(c * k) := neg_pos.mpr (mul_neg_of_pos_of_neg hc hk)
  have hbase : 0 < lam * (f - b) + (f + lam) * ℓ := by positivity
  refine ⟨by unfold heldA₂; positivity, by unfold heldA₁; linarith, ?_⟩
  have hg : 0 < heldA₂ f lam ℓ * heldA₁ f b c lam k ℓ - heldA₀ f b c lam k h ℓ := by
    rw [held_gap_identity]
    have hterm : 0 < -(c * k * (f + ℓ)) := by
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hk) (by positivity))
    have hp : 0 < (f + lam) * lam * (f - b) +
        (f + lam) * (f + lam + ℓ) * ℓ + c * lam * h := by positivity
    linarith
  linarith

theorem held_boundary_identity {ν p w γ s w' f b c lam k h ℓ : ℝ}
    (hf : f = ν * (1 - p * w)) (hb : b = ν * p * γ) (hc : c = ν * p * s)
    (hkh : k + h = ℓ * w') :
    heldA₀ f b c lam k h ℓ = lam * ℓ * ν * (1 - p * (w + γ + s * w')) := by
  unfold heldA₀
  rw [hf, hb, hc, hkh]
  ring

end
end MindFormal.CompanionAttention
