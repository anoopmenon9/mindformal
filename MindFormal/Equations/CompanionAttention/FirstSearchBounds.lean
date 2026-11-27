/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.FirstCrossing
import MindFormal.Tools.CompanionAttention.Latency

/-! The V3 logarithmic crossing calculation, with its infinite-time branch. -/

namespace MindFormal.CompanionAttention
noncomputable section

theorem reference_hit_pos {ν K z h : ℝ} (hν : 0 < ν) (hz : z < h) (hK : h < K) :
    0 < referenceLatency ν K z h := passageTime_pos hν hz hK

theorem reference_hit_level {ν K z h : ℝ} (hν : 0 < ν) (hz : z < h) (hK : h < K) :
    referenceActivity ν K z (referenceLatency ν K z h) = h :=
  referenceActivity_at_passage hν hz hK

theorem reference_before_hit {ν K z h t : ℝ} (hν : 0 < ν) (hz : z < h) (hK : h < K)
    (ht : t < referenceLatency ν K z h) : referenceActivity ν K z t < h := by
  exact lt_of_not_ge (fun hh ↦ (not_le_of_gt ht) ((qualification_iff hν hz hK).mp hh))

theorem reference_below_limit {ν K z h t : ℝ} (hν : 0 < ν) (hz : z < h)
    (hK : K ≤ h) (ht : 0 ≤ t) : referenceActivity ν K z t < h := by
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfirst := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hK) (sub_nonneg.mpr he)
  have hsecond := mul_neg_of_neg_of_pos (sub_neg.mpr hz) (Real.exp_pos (-ν * t))
  dsimp [referenceActivity]
  nlinarith

end
end MindFormal.CompanionAttention
