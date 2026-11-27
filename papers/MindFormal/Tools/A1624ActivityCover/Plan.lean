/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1043LongRunAttention.Plan

set_option linter.style.header false

namespace MindFormal.A1043LongRunAttention

noncomputable section

open scoped NNReal

private theorem clipD_mono (d : ℝ) : Monotone (clipD d) :=
  fun _ _ h ↦ min_le_min (max_le_max h le_rfl) le_rfl

/-- The stages partition the clipped elapsed time. -/
theorem sum_clipD_stages {d : ℝ} (hd : 0 ≤ d) (N : ℕ) (u : ℝ) :
    ∑ k ∈ Finset.range N, clipD d (u - k * d) = clipD (N * d) u := by
  induction N with
  | zero => simp [clipD]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_mul, one_mul]
    have hn : 0 ≤ (n : ℝ) * d := by positivity
    by_cases hu : u ≤ n * d
    · rw [clipD_of_nonpos hd (sub_nonpos.mpr hu), add_zero]
      unfold clipD
      have hm : max u 0 ≤ n * d := max_le hu hn
      rw [min_eq_left hm, min_eq_left (hm.trans (by linarith))]
    · have hnu : (n : ℝ) * d ≤ u := le_of_not_ge hu
      rw [clipD_of_ge hn hnu]
      by_cases ht : u ≤ n * d + d
      · rw [clipD_of_mem (sub_nonneg.mpr hnu) (by linarith),
          clipD_of_mem (hn.trans hnu) ht]
        ring
      · rw [clipD_of_ge hd (by linarith), clipD_of_ge (by positivity) (le_of_not_ge ht)]

/-- A control with slopes bounded by K is K-Lipschitz across the whole
interval, including its constant continuations. -/
theorem planPath_lipschitz_of_slope_bound {ν d : ℝ} (hd : 0 ≤ d) (N : ℕ)
    (amp dir : ℕ → ℝ) (K : ℝ≥0)
    (hK : ∀ k < N, |ν * amp k * dir k| ≤ K) :
    LipschitzWith K (planPath ν d N amp dir) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  wlog huv : v ≤ u generalizing u v
  · simpa only [dist_comm] using this v u (le_of_not_ge huv)
  simp only [planPath, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range N, |ν * amp k * dir k * clipD d (u - k * d) -
        ν * amp k * dir k * clipD d (v - k * d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (K : ℝ) * (clipD d (u - k * d) - clipD d (v - k * d)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h : 0 ≤ clipD d (u - k * d) - clipD d (v - k * d) :=
        sub_nonneg.mpr (clipD_mono d (sub_le_sub_right huv _))
      rw [← mul_sub, abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hK k (Finset.mem_range.mp hk)) h
    _ = (K : ℝ) * (clipD (N * d) u - clipD (N * d) v) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_clipD_stages hd, sum_clipD_stages hd]
    _ ≤ (K : ℝ) * (u - v) := by
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      have h := (clipD_lipschitz (N * d)).dist_le_mul u v
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr huv),
        abs_of_nonneg (sub_nonneg.mpr (clipD_mono _ huv))] using h

end
end MindFormal.A1043LongRunAttention
