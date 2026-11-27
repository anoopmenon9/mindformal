/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.HeldSpectral

/-! The printed equilibrium and derivative-sign subclass of 04.12. -/

namespace MindFormal.CompanionAttention
noncomputable section

structure HeldPoint {n} (P : HeldParameters n) (s w : ℝ) : Prop where
  ν_pos : 0 < P.ν
  σ_pos : 0 < P.σ
  g_pos : 0 < P.g
  m_pos : 0 < P.m
  a_pos : 0 < P.a
  γ_pos : 0 < P.γ
  lam_pos : 0 < P.lam
  τ_pos : 0 < P.τ
  η_pos : ∀ b, 0 < P.η b
  β_pos : 0 < P.β
  β_lt_one : P.β < 1
  s_pos : 0 < s
  range : s + P.g < 1
  relation : w = ((1 - P.β) * P.a + P.β * s) / (P.β + (1 - P.β) * s)
  input : P.a + P.γ * s + w * s = P.σ * (s + P.g) / (1 - s - P.g)
  frozen : P.ν * heldSlope P s w * P.γ < P.ν * (1 - heldSlope P s w * w)
  b_pos : 0 < P.ν * heldSlope P s w * P.γ
  k_neg : -P.m * (1 - P.β) * P.a < 0
  h_pos : 0 < P.m * ((1 - P.β) * (P.a - w * s) + P.β * s)
  wprime_pos : 0 < heldWPrime P s

theorem HeldPoint.ds_pos {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w) :
    0 < P.β + (1 - P.β) * s := by
  have := H.β_pos
  have := H.β_lt_one
  have := H.s_pos
  positivity

theorem HeldPoint.input_pos {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w) :
    0 < P.a + P.γ * s + w * s := by
  rw [H.input]
  exact div_pos (mul_pos H.σ_pos (add_pos H.s_pos H.g_pos)) (by linarith [H.range])

theorem HeldPoint.den_ne {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w) :
    P.σ + (P.a + P.γ * s + w * s) ≠ 0 := ne_of_gt (add_pos H.σ_pos H.input_pos)

theorem HeldPoint.target {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w) :
    (P.a + P.γ * s + w * s) / (P.σ + (P.a + P.γ * s + w * s)) - P.g = s := by
  have hd : 1 - s - P.g ≠ 0 := ne_of_gt (by linarith [H.range])
  have he := (eq_div_iff hd).mp H.input
  apply sub_eq_iff_eq_add.mpr
  apply (div_eq_iff H.den_ne).mpr
  nlinarith [he]

theorem HeldPoint.relation_equation {n} {P : HeldParameters n} {s w : ℝ}
    (H : HeldPoint P s w) :
    (1 - P.β) * P.a + P.β * s = w * (P.β + (1 - P.β) * s) :=
  ((eq_div_iff H.ds_pos.ne').mp H.relation).symm

theorem HeldPoint.constant_term {n} {P : HeldParameters n} {s w : ℝ}
    (H : HeldPoint P s w) :
    heldA₀ (P.ν * (1 - heldSlope P s w * w)) (P.ν * heldSlope P s w * P.γ)
        (P.ν * heldSlope P s w * s) P.lam (-P.m * (1 - P.β) * P.a)
        (P.m * ((1 - P.β) * (P.a - w * s) + P.β * s))
        (P.m * s * (P.β + (1 - P.β) * s)) =
      P.lam * (P.m * s * (P.β + (1 - P.β) * s)) * P.ν *
        (1 - heldSlope P s w * (w + P.γ + s * heldWPrime P s)) :=
  held_boundary_identity rfl rfl rfl (held_feedback_identity P H.ds_pos.ne' H.relation)

theorem held_subcritical {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w)
    (hloop : heldSlope P s w * (w + P.γ + s * heldWPrime P s) < 1) :
    ∀ z : ℂ, Module.End.HasEigenvalue
      (((heldFullMatrix P s w).map (fun x : ℝ ↦ (x : ℂ))).toLin') z → z.re < 0 := by
  have hp : 0 < heldSlope P s w := div_pos H.σ_pos (sq_pos_of_ne_zero H.den_ne)
  have hc := mul_pos (mul_pos H.ν_pos hp) H.s_pos
  have hℓ := mul_pos (mul_pos H.m_pos H.s_pos) H.ds_pos
  have hconst : 0 <
      heldA₀ (P.ν * (1 - heldSlope P s w * w)) (P.ν * heldSlope P s w * P.γ)
        (P.ν * heldSlope P s w * s) P.lam (-P.m * (1 - P.β) * P.a)
        (P.m * ((1 - P.β) * (P.a - w * s) + P.β * s))
        (P.m * s * (P.β + (1 - P.β) * s)) := by
    rw [H.constant_term]
    exact mul_pos (mul_pos (mul_pos H.lam_pos hℓ) H.ν_pos) (sub_pos.mpr hloop)
  apply full_block_stable _ H.frozen H.b_pos hc H.lam_pos H.k_neg H.h_pos hℓ hconst
  intro b
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (H.η_pos b))
    (sq_pos_of_pos H.s_pos)) H.τ_pos

theorem held_supercritical {n} {P : HeldParameters n} {s w : ℝ} (H : HeldPoint P s w)
    (hloop : 1 < heldSlope P s w * (w + P.γ + s * heldWPrime P s)) :
    ∃ r : ℝ, 0 < r ∧ Module.End.HasEigenvalue
      (((heldFullMatrix P s w).map (fun x : ℝ ↦ (x : ℂ))).toLin') (r : ℂ) := by
  have hp : 0 < heldSlope P s w := div_pos H.σ_pos (sq_pos_of_ne_zero H.den_ne)
  have hc := mul_pos (mul_pos H.ν_pos hp) H.s_pos
  have hℓ := mul_pos (mul_pos H.m_pos H.s_pos) H.ds_pos
  have hconst :
      heldA₀ (P.ν * (1 - heldSlope P s w * w)) (P.ν * heldSlope P s w * P.γ)
        (P.ν * heldSlope P s w * s) P.lam (-P.m * (1 - P.β) * P.a)
        (P.m * ((1 - P.β) * (P.a - w * s) + P.β * s))
        (P.m * s * (P.β + (1 - P.β) * s)) < 0 := by
    rw [H.constant_term]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos H.lam_pos hℓ) H.ν_pos)
      (sub_neg.mpr hloop)
  exact full_block_positive_eigenvalue _ H.frozen H.b_pos hc H.lam_pos H.k_neg H.h_pos hℓ hconst

end
end MindFormal.CompanionAttention
