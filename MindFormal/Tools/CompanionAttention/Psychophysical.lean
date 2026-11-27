/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! The explicitly held comparison in 02.13. These functions describe the
reference comparison, rather than a noise-free admitted mind. -/

namespace MindFormal.CompanionAttention

noncomputable section

open Filter Set
open scoped Topology

/-- The target difference in the paired comparison code, including the
common floor and every other content's positive load. -/
def comparisonShare (K k J Δ : ℝ) : ℝ := k * Δ / (K + 2 * k * J + k * Δ)

/-- The inverse reference target difference. -/
def comparisonIncrement (K k J q : ℝ) : ℝ := (K / k + 2 * J) * q / (1 - q)

/-- The reference interquartile half-distance. -/
def comparisonJND (K k J c : ℝ) : ℝ := c * (K / k + 2 * J) / (1 - c ^ 2)

theorem comparison_inverse {K k J q : ℝ} (hk : k ≠ 0)
    (hq : q ≠ 1) (hbase : K + 2 * k * J ≠ 0) :
    comparisonShare K k J (comparisonIncrement K k J q) = q := by
  unfold comparisonShare comparisonIncrement
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have he : K + 2 * k * J + k * ((K / k + 2 * J) * q / (1 - q)) =
      (K + 2 * k * J) / (1 - q) := by
    field_simp [hk, hq']
    ring
  rw [he]
  apply (div_eq_iff (div_ne_zero hbase hq')).mpr
  field_simp [hk, hq']

theorem comparison_half_distance {K k J c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (comparisonIncrement K k J c - comparisonIncrement K k J (-c)) / 2 =
      comparisonJND K k J c := by
  unfold comparisonIncrement comparisonJND
  have hm : 1 - c ≠ 0 := by linarith
  have hp : 1 + c ≠ 0 := by linarith
  have hs : 1 - c ^ 2 ≠ 0 := by nlinarith
  generalize K / k + 2 * J = A
  simp only [sub_neg_eq_add]
  field_simp [hm, hp, hs]
  ring

theorem comparison_fraction {K k J c : ℝ} (hJ : J ≠ 0) :
    comparisonJND K k J c / J = (2 * c + c * (K / k) / J) / (1 - c ^ 2) := by
  unfold comparisonJND
  field_simp
  ring

theorem comparison_fraction_limit (K k c : ℝ) :
    Tendsto (fun J : ℝ ↦ comparisonJND K k J c / J) atTop
      (𝓝 (2 * c / (1 - c ^ 2))) := by
  have h : Tendsto (fun J : ℝ ↦ (2 * c + c * (K / k) / J) / (1 - c ^ 2)) atTop
      (𝓝 (2 * c / (1 - c ^ 2))) := by
    have hd : Tendsto (fun J : ℝ ↦ c * (K / k) / J) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ 2 * c) atTop (𝓝 (2 * c))).add hd).div_const
        (1 - c ^ 2)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
  exact (comparison_fraction (ne_of_gt hJ)).symm

end
end MindFormal.CompanionAttention
