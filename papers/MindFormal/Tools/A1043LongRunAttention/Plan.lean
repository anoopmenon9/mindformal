/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Analysis.Normed.Ring.Lemmas
set_option linter.style.header false

/-! Paper 2, long-run attention, §2: the planned innovation paths. Stage `k < K` occupies
`[kd, (k + 1)d]`; on it a coordinate's planned innovation moves with slope `ν·b_k·σ_k`, with
`σ_k = ±1`. The path is a finite sum of clipped lines: it starts at zero, has exactly that
increment on each stage, and is Lipschitz with an explicit constant. These are paths of the
original innovations' event, not a control added to the mind. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set
open scoped NNReal

/-- The clip of `x` to `[0, d]`. -/
def clipD (d x : ℝ) : ℝ := min (max x 0) d

theorem clipD_of_nonpos {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ 0) : clipD d x = 0 := by
  unfold clipD; rw [max_eq_right hx, min_eq_left hd]

theorem clipD_of_ge {d x : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) : clipD d x = d := by
  unfold clipD; rw [max_eq_left (hd.trans hx), min_eq_right hx]

theorem clipD_of_mem {d x : ℝ} (hx0 : 0 ≤ x) (hxd : x ≤ d) : clipD d x = x := by
  unfold clipD; rw [max_eq_left hx0, min_eq_left hxd]

theorem clipD_lipschitz (d : ℝ) : LipschitzWith 1 (clipD d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clipD]
  calc |min (max x 0) d - min (max y 0) d| ≤ max |max x 0 - max y 0| |d - d| :=
        abs_min_sub_min_le_max _ _ _ _
    _ ≤ |x - y| := by
        rw [sub_self, abs_zero]
        exact max_le (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _)

/-- A finite combination of Lipschitz functions is Lipschitz. -/
theorem sum_lipschitz {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzWith (K i) (f i)) (a : ι → ℝ) :
    LipschitzWith (∑ i ∈ s, ‖a i‖₊ * K i) (fun u ↦ ∑ i ∈ s, a i * f i u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := (hf i).dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq] at h

/-- The planned path: stage `k < K` contributes `ν·b_k·σ_k` times the clipped time spent in it. -/
def planPath (ν d : ℝ) (K : ℕ) (amp dir : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ν * amp k * dir k * clipD d (u - k * d)

theorem planPath_zero {ν d : ℝ} (hd : 0 ≤ d) (K : ℕ) (amp dir : ℕ → ℝ) :
    planPath ν d K amp dir 0 = 0 := by
  unfold planPath
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have : 0 ≤ (k : ℝ) * d := by positivity
  rw [clipD_of_nonpos hd (by linarith), mul_zero]

/-- **The stage increment.** On stage `k < K` the planned path moves with slope `ν·b_k·σ_k`. -/
theorem planPath_step {ν d : ℝ} (hd : 0 ≤ d) {K k : ℕ} (hk : k < K) (amp dir : ℕ → ℝ) {v : ℝ}
    (hv0 : 0 ≤ v) (hvd : v ≤ d) :
    planPath ν d K amp dir (k * d + v) - planPath ν d K amp dir (k * d) =
      ν * amp k * dir k * v := by
  unfold planPath
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [← mul_sub, sub_self, add_sub_cancel_left, clipD_of_mem hv0 hvd,
      clipD_of_nonpos hd le_rfl, sub_zero]
  · intro k' _ hne
    rw [← mul_sub]
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      have e1 : d ≤ k * d + v - k' * d := by nlinarith
      have e2 : d ≤ k * d - k' * d := by nlinarith
      rw [clipD_of_ge hd e1, clipD_of_ge hd e2, sub_self, mul_zero]
    · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      have e1 : k * d + v - k' * d ≤ 0 := by nlinarith
      have e2 : k * d - k' * d ≤ 0 := by nlinarith
      rw [clipD_of_nonpos hd e1, clipD_of_nonpos hd e2, sub_self, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

/-- The planned path's Lipschitz constant. -/
def planLip (ν : ℝ) (K : ℕ) (amp dir : ℕ → ℝ) : ℝ≥0 :=
  ∑ k ∈ Finset.range K, ‖ν * amp k * dir k‖₊ * 1

theorem planPath_lipschitz (ν d : ℝ) (K : ℕ) (amp dir : ℕ → ℝ) :
    LipschitzWith (planLip ν K amp dir) (planPath ν d K amp dir) := by
  have h := sum_lipschitz (Finset.range K) (fun k u ↦ clipD d (u - k * d)) (fun _ ↦ 1)
    (fun k ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h := (clipD_lipschitz d).dist_le_mul (x - k * d) (y - k * d)
      rwa [dist_sub_right] at h)
    (fun k ↦ ν * amp k * dir k)
  exact h

theorem planPath_continuous (ν d : ℝ) (K : ℕ) (amp dir : ℕ → ℝ) :
    Continuous (planPath ν d K amp dir) :=
  (planPath_lipschitz ν d K amp dir).continuous

end
end MindFormal.A1043LongRunAttention
