/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Variation-of-constants facts used by the carried pairing history. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory

def linearFlow (a f : ℝ → ℝ) (w t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, a s)) *
    (w + ∫ s in (0 : ℝ)..t, Real.exp (∫ u in (0 : ℝ)..s, a u) * f s)

theorem integral_derivative {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem linearFlow_derivative {a f : ℝ → ℝ} (ha : Continuous a) (hf : Continuous f)
    (w t : ℝ) : HasDerivAt (linearFlow a f w)
      (f t - a t * linearFlow a f w t) t := by
  have hA := integral_derivative ha t
  have hAc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, a s) :=
    continuous_iff_continuousAt.mpr fun t ↦ (integral_derivative ha t).continuousAt
  have hF : Continuous (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u) * f s) :=
    (Real.continuous_exp.comp hAc).mul hf
  have h := (hA.neg.exp).mul ((integral_derivative hF t).const_add w)
  have he : Real.exp (-(∫ s in (0 : ℝ)..t, a s)) *
      Real.exp (∫ s in (0 : ℝ)..t, a s) = 1 := by
    rw [← Real.exp_add]; simp
  convert h using 1
  · rfl
  · dsimp [linearFlow]
    linear_combination -(f t) * he

theorem linearFlow_continuous {a f : ℝ → ℝ} (ha : Continuous a) (hf : Continuous f)
    (w : ℝ) : Continuous (linearFlow a f w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (linearFlow_derivative ha hf w t).continuousAt

@[simp] theorem linearFlow_zero (a f : ℝ → ℝ) (w : ℝ) : linearFlow a f w 0 = w := by
  simp [linearFlow]

theorem linearFlow_nonneg {a f : ℝ → ℝ} {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s) : 0 ≤ linearFlow a f w t := by
  unfold linearFlow
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg hw
  exact intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hf s hs)

theorem linearFlow_initial_order (a f : ℝ → ℝ) {u v : ℝ} (h : u ≤ v) (t : ℝ) :
    linearFlow a f u t ≤ linearFlow a f v t := by
  unfold linearFlow
  gcongr

theorem linearFlow_initial_strict (a f : ℝ → ℝ) {u v : ℝ} (h : u < v) (t : ℝ) :
    linearFlow a f u t < linearFlow a f v t := by
  unfold linearFlow
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

theorem linearFlow_deficit {a f : ℝ → ℝ} (ha : Continuous a) (hf : Continuous f)
    (w k t : ℝ) :
    k - linearFlow a f w t = linearFlow a (fun s ↦ a s * k - f s) (k - w) t := by
  have hAc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, a s) :=
    continuous_iff_continuousAt.mpr fun t ↦ (integral_derivative ha t).continuousAt
  have hE : Continuous (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, a s)) :=
    Real.continuous_exp.comp hAc
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (∫ u in (0 : ℝ)..s, a u) * a s) =
      Real.exp (∫ u in (0 : ℝ)..t, a u) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (integral_derivative ha s).exp) ((hE.mul ha).intervalIntegrable _ _)]
    simp
  have he : Real.exp (-(∫ s in (0 : ℝ)..t, a s)) *
      Real.exp (∫ s in (0 : ℝ)..t, a s) = 1 := by rw [← Real.exp_add]; simp
  unfold linearFlow
  simp_rw [mul_sub, show ∀ s, Real.exp (∫ u in (0 : ℝ)..s, a u) * (a s * k) =
    (Real.exp (∫ u in (0 : ℝ)..s, a u) * a s) * k from fun s ↦ by ring]
  rw [intervalIntegral.integral_sub
    (f := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u) * a s * k)
    (g := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u) * f s) (((hE.mul ha).mul
      (continuous_const : Continuous (fun _ : ℝ ↦ k))).intervalIntegrable _ _)
    ((hE.mul hf).intervalIntegrable _ _), intervalIntegral.integral_mul_const, hi]
  linear_combination -k * he

theorem linearFlow_le_constant {a f : ℝ → ℝ} (ha : Continuous a) (hf : Continuous f)
    {w k t : ℝ} (hw : w ≤ k) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, f s ≤ a s * k) : linearFlow a f w t ≤ k := by
  have hh := linearFlow_nonneg (a := a) (f := fun s ↦ a s * k - f s)
    (sub_nonneg.mpr hw) ht (fun s hs ↦ sub_nonneg.mpr (h s hs))
  rw [← linearFlow_deficit ha hf] at hh
  linarith

theorem linear_nonneg_of_derivative {a f y : ℝ → ℝ} (ha : Continuous a)
    {t : ℝ} (ht : 0 ≤ t) (hy : ContinuousOn y (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt y (f s - a s * y s) s)
    (h0 : 0 ≤ y 0) (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s) : 0 ≤ y t := by
  let z := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u) * y s
  have hE : Continuous (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, a u)) :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr
      fun s ↦ (integral_derivative ha s).continuousAt)
  have hz : ∀ s ∈ Icc 0 t, HasDerivAt z
      (Real.exp (∫ u in (0 : ℝ)..s, a u) * f s) s := by
    intro s hs
    convert ((integral_derivative ha s).exp).mul (hd s hs) using 1; ring
  have hm : MonotoneOn z (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (hE.continuousOn.mul hy)
    (fun s hs ↦ (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (by
      intro s hs
      rw [(hz s (interior_subset hs)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hf s (interior_subset hs)))
  have hzt := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hz0 : z 0 = y 0 := by simp [z]
  rw [hz0] at hzt
  have hn : 0 ≤ z t := h0.trans hzt
  dsimp [z] at hn
  nlinarith [Real.exp_pos (∫ u in (0 : ℝ)..t, a u)]

end
end MindFormal.A716RecallConsumers
