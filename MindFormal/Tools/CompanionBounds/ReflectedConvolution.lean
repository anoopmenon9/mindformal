/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.DampedHistory

/-! Reflected variation of constants. Discounted variation is written in
integration - by - parts form, so it applies to both a continuous innovation and
the actual continuous minimal floor regulator without differentiating either. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Integration by parts against the decaying exponential. The path
may be an innovation or a finite variation boundary push. -/
def discountedVariation (nu : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t - nu * ∫ s in (0 : ℝ)..t, Real.exp (-nu * (t - s)) * a s

theorem discountedVariation_add {H : ℝ} (nu : ℝ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (uIcc 0 H)) (hb : ContinuousOn b (uIcc 0 H)) :
    discountedVariation nu (fun s ↦ a s + b s) H = 
      discountedVariation nu a H + discountedVariation nu b H := by
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * a s) volume 0 H :=
    ha.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hib : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * b s) volume 0 H :=
    hb.intervalIntegrable.continuousOn_mul (by fun_prop)
  unfold discountedVariation
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hia hib]
  ring

/-- The signed variant retains subtraction of a cap push. There is
therefore no universal positive bias conclusion on a capped domain. -/
theorem discountedVariation_sub {H : ℝ} (nu : ℝ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (uIcc 0 H)) (hb : ContinuousOn b (uIcc 0 H)) :
    discountedVariation nu (fun s ↦ a s - b s) H = 
      discountedVariation nu a H - discountedVariation nu b H := by
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * a s) volume 0 H :=
    ha.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hib : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * b s) volume 0 H :=
    hb.intervalIntegrable.continuousOn_mul (by fun_prop)
  unfold discountedVariation
  simp_rw [show ∀ s : ℝ, Real.exp (-nu * (H - s)) * (a s - b s) = 
    Real.exp (-nu * (H - s)) * a s - Real.exp (-nu * (H - s)) * b s
    from fun _ ↦ mul_sub _ _ _]
  rw [intervalIntegral.integral_sub hia hib]
  ring

/-- Exact damped integral identity, allowing arbitrary continuous
innovations and boundary terms. No derivative or variation norm of the
innovation is used. -/
theorem damped_convolution {nu H : ℝ} (hn : 0 < nu) (hH : 0 ≤ H)
    (x a target : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (ha : ContinuousOn a (Icc 0 H)) (ha0 : a 0 = 0)
    (ht : IntervalIntegrable target volume 0 H)
    (heq : ∀ t ∈ Icc (0 : ℝ) H,
      x t = x 0 + (∫ s in (0 : ℝ)..t, nu * (target s - x s)) + a t) :
    x H = expConv nu (x 0) target H + discountedVariation nu a H := by
  have hi := damped_history_from_origin hn hH x a target hx ha ha0 ht heq
  have hai : IntervalIntegrable a volume 0 H := ha.intervalIntegrable_of_Icc hH
  have hit : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * target s) volume 0 H :=
    ht.continuousOn_mul (by fun_prop)
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu * (H - s)) * a s) volume 0 H :=
    hai.continuousOn_mul (by fun_prop)
  rw [expConv_eq] at hi ⊢
  simp_rw [show ∀ s : ℝ, Real.exp (-nu * (H - s)) * (target s - a s) = 
    Real.exp (-nu * (H - s)) * target s - Real.exp (-nu * (H - s)) * a s
    from fun _ ↦ mul_sub _ _ _] at hi
  rw [intervalIntegral.integral_sub hit hia] at hi
  unfold discountedVariation
  linarith

/-- A monotone zero start floor push has a nonnegative discounted
contribution. It vanishes at an endpoint exactly when no push has
accumulated anywhere in that prefix. -/
theorem push_contribution {nu H : ℝ} (hn : 0 < nu) (hH : 0 ≤ H)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 H)) (hk0 : k 0 = 0)
    (hkm : MonotoneOn k (Icc 0 H)) :
    Real.exp (-nu * H) * k H ≤ discountedVariation nu k H ∧
      0 ≤ discountedVariation nu k H ∧
      (discountedVariation nu k H = 0 ↔ ∀ t ∈ Icc (0 : ℝ) H, k t = 0) := by
  have hkH : 0 ≤ k H := by simpa [hk0] using hkm ⟨le_rfl, hH⟩ ⟨hH, le_rfl⟩ hH
  have hb : (∫ s in (0 : ℝ)..H, Real.exp (-nu * (H - s)) * k s) ≤
      ∫ s in (0 : ℝ)..H, Real.exp (-nu * (H - s)) * k H := by
    apply intervalIntegral.integral_mono_on hH
      ((hk.intervalIntegrable_of_Icc hH).continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous
        (fun s : ℝ ↦ Real.exp (-nu * (H - s)) * k H)).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hkm hs ⟨hH, le_rfl⟩ hs.2) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hb
  have he := expKernel_integral hn H
  have hlo : Real.exp (-nu * H) * k H ≤ discountedVariation nu k H := by
    have hh := mul_le_mul_of_nonneg_left hb hn.le
    unfold discountedVariation
    nlinarith [he]
  refine ⟨hlo, (mul_nonneg (Real.exp_pos _).le hkH).trans hlo, ?_⟩
  constructor
  · intro hz t ht
    have hend : k H = 0 := by nlinarith [Real.exp_pos (-nu * H)]
    have h1 := hkm ⟨le_rfl, hH⟩ ht ht.1
    have h2 := hkm ht ⟨hH, le_rfl⟩ ht.2
    rw [hk0] at h1
    rw [hend] at h2
    exact le_antisymm h2 h1
  · intro hz
    unfold discountedVariation
    rw [hz H ⟨hH, le_rfl⟩]
    have hi : (∫ s in (0 : ℝ)..H, Real.exp (-nu * (H - s)) * k s) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..H, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          change Real.exp (-nu * (H - s)) * k s = 0
          rw [uIcc_of_le hH] at hs
          rw [hz s hs, mul_zero]
        _ = 0 := by simp
    rw [hi]
    ring

end
end MindFormal.CompanionBounds
