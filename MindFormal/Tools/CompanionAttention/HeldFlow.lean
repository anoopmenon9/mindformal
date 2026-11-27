/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.HeldMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The complete single-content held drift and its derivative, with every
identity-response value coordinate retained. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set Filter
open scoped Topology BigOperators

structure HeldParameters (n : ℕ) where
  ν : ℝ
  σ : ℝ
  g : ℝ
  β : ℝ
  m : ℝ
  a : ℝ
  γ : ℝ
  lam : ℝ
  τ : ℝ
  η : Fin n → ℝ

abbrev HeldState (n : ℕ) := (Fin 3 ⊕ Fin n) → ℝ

def heldRaw {n} (P : HeldParameters n) (z : HeldState n) : ℝ :=
  P.a + P.γ * z (.inl 1) + z (.inl 2) * z (.inl 0)

def heldFullFlow {n} (P : HeldParameters n) (z : HeldState n) : HeldState n :=
  Sum.elim
    ![P.ν * (max (max (heldRaw P z) 0 / (P.σ + max (heldRaw P z) 0) - P.g) 0 - z (.inl 0)),
      P.lam * (z (.inl 0) - z (.inl 1)),
      P.m * ((1 - P.β) * z (.inl 1) * (P.a - z (.inl 2) * z (.inl 0)) +
        P.β * z (.inl 0) * (z (.inl 1) - z (.inl 2)))]
    (fun b ↦ P.η b * z (.inl 1) *
      (P.lam * (z (.inl 0) - z (.inl 1)) - z (.inl 1) / P.τ) * z (.inr b))

def heldEquilibrium {n} (s w : ℝ) : HeldState n := Sum.elim ![s, s, w] 0

def heldSlope {n} (P : HeldParameters n) (s w : ℝ) : ℝ :=
  P.σ / (P.σ + (P.a + P.γ * s + w * s)) ^ 2

def heldFullMatrix {n} (P : HeldParameters n) (s w : ℝ) :
    Matrix (Fin 3 ⊕ Fin n) (Fin 3 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (heldJacobian (P.ν * (1 - heldSlope P s w * w)) (P.ν * heldSlope P s w * P.γ)
      (P.ν * heldSlope P s w * s) P.lam (-P.m * (1 - P.β) * P.a)
      (P.m * ((1 - P.β) * (P.a - w * s) + P.β * s))
      (P.m * s * (P.β + (1 - P.β) * s)))
    0 0 (Matrix.diagonal (fun b ↦ -P.η b * s ^ 2 / P.τ))

theorem held_full_linearization {n} (P : HeldParameters n) {s w : ℝ}
    (hs : 0 < s) (hI : 0 < P.a + P.γ * s + w * s)
    (hden : P.σ + (P.a + P.γ * s + w * s) ≠ 0)
    (hx : (P.a + P.γ * s + w * s) / (P.σ + (P.a + P.γ * s + w * s)) - P.g = s)
    (hw : (1 - P.β) * P.a + P.β * s = w * (P.β + (1 - P.β) * s))
    (v : HeldState n) :
    HasDerivAt (fun t : ℝ ↦ heldFullFlow P (heldEquilibrium s w + t • v))
      ((heldFullMatrix P s w).mulVec v) 0 := by
  let z := heldEquilibrium (n := n) s w
  have hd (j) : HasDerivAt (fun t : ℝ ↦ (z + t • v) j) (v j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (z j)
  have hraw := ((hd (.inl 1)).const_mul P.γ).add
    ((hd (.inl 2)).mul (hd (.inl 0))) |>.const_add P.a
  have hraw0 : heldRaw P z = P.a + P.γ * s + w * s := by simp [heldRaw, z, heldEquilibrium]
  have hraw' : HasDerivAt (fun t : ℝ ↦ heldRaw P (z + t • v))
      (P.γ * v (.inl 1) + (w * v (.inl 0) + v (.inl 2) * s)) 0 := by
    convert hraw using 1
    · funext t
      simp [heldRaw, z, heldEquilibrium]
      ring
    · simp [z, heldEquilibrium]
      ring
  have heI : ∀ᶠ t : ℝ in 𝓝 0, 0 < heldRaw P (z + t • v) := by
    apply (hraw'.continuousAt.tendsto.eventually (lt_mem_nhds ?_))
    simpa only [zero_smul, add_zero, hraw0] using hI
  have hratio := (hraw'.div (hraw'.const_add P.σ) (by simpa [hraw0] using hden)).sub_const P.g
  have heT : ∀ᶠ t : ℝ in 𝓝 0,
      0 < heldRaw P (z + t • v) / (P.σ + heldRaw P (z + t • v)) - P.g := by
    apply hratio.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
    simpa only [Pi.div_apply, zero_smul, add_zero, hraw0, hx] using hs
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with j | b
  · fin_cases j
    · have he : (fun t : ℝ ↦ heldFullFlow P (z + t • v) (.inl 0)) =ᶠ[𝓝 0]
          (fun t ↦ P.ν * (heldRaw P (z + t • v) / (P.σ + heldRaw P (z + t • v)) -
            P.g - (z + t • v) (.inl 0))) := by
        filter_upwards [heI, heT] with t hi ht
        simp [heldFullFlow, max_eq_left hi.le, max_eq_left ht.le]
      apply (HasDerivAt.congr_of_eventuallyEq _ he)
      convert (hratio.sub (hd (.inl 0))).const_mul P.ν using 1
      dsimp [heldFullMatrix, heldJacobian, Matrix.mulVec, dotProduct,
        heldSlope, heldRaw, z, heldEquilibrium]
      simp [Fin.sum_univ_succ]
      field_simp
      ring
    · convert ((hd (.inl 0)).sub (hd (.inl 1))).const_mul P.lam using 1
      · simp [heldFullFlow, z]
      · simp [heldFullMatrix, heldJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
    · have hw' := (((hd (.inl 1)).const_mul (1 - P.β)).mul
          ((hasDerivAt_const (0 : ℝ) P.a).sub ((hd (.inl 2)).mul (hd (.inl 0))))).add
          (((hd (.inl 0)).const_mul P.β).mul ((hd (.inl 1)).sub (hd (.inl 2))))
      convert hw'.const_mul P.m using 1
      · simp [heldFullFlow, z]
      · dsimp [heldFullMatrix, heldJacobian, Matrix.mulVec, dotProduct, z, heldEquilibrium]
        simp only [neg_mul, Fin.isValue, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val,
          Matrix.cons_val_one, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_sub, neg_add_rev, Fin.sum_univ_succ]
        dsimp
        have he : -(1 - P.β) * s * w + P.β * (s - w) = -(1 - P.β) * P.a := by
          nlinarith [hw]
        linear_combination -P.m * v (.inl 0) * he
  · have hv := (((hd (.inl 1)).const_mul (P.η b)).mul
        (((hd (.inl 0)).sub (hd (.inl 1))).const_mul P.lam |>.sub
          ((hd (.inl 1)).div_const P.τ))).mul (hd (.inr b))
    convert hv using 1
    · funext t
      rfl
    · dsimp [heldFullMatrix, Matrix.mulVec, dotProduct, z, heldEquilibrium]
      simp [Matrix.diagonal_apply]
      ring

end
end MindFormal.CompanionAttention
