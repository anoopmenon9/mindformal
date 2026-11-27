/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Reference threshold latencies. The live native-clock transfer is a
separate statement and cannot be inferred from this held calculation. -/

namespace MindFormal.CompanionAttention
noncomputable section

def referenceLatency (ν T z w : ℝ) : ℝ := Real.log ((T - z) / (T - w)) / ν

theorem referenceLatency_strict {ν T₁ T₂ z₁ z₂ w : ℝ} (hν : 0 < ν)
    (hT : T₁ < T₂) (hz : z₁ ≤ z₂) (hzw : z₂ < w) (hwT : w < T₁) :
    referenceLatency ν T₂ z₂ w < referenceLatency ν T₁ z₁ w := by
  have hden₁ : 0 < T₁ - w := sub_pos.mpr hwT
  have hden₂ : 0 < T₂ - w := by linarith
  have hn₁ : 0 < T₁ - z₁ := by linarith
  have hn₂ : 0 < T₂ - z₂ := by linarith
  have hratio : (T₂ - z₂) / (T₂ - w) < (T₁ - z₁) / (T₁ - w) := by
    apply (div_lt_div_iff₀ hden₂ hden₁).mpr
    have hp := mul_pos (sub_pos.mpr hT) (show 0 < w - z₁ by linarith)
    have hq := mul_nonneg (sub_nonneg.mpr hz) hden₁.le
    nlinarith
  unfold referenceLatency
  exact (div_lt_div_iff_of_pos_right hν).mpr
    ((Real.log_lt_log_iff (div_pos hn₂ hden₂) (div_pos hn₁ hden₁)).mpr hratio)

theorem cue_targets_strict {K a b h g : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hb : 0 ≤ b) (hh : 0 < h) :
    a / (K + a + b + h) - g < a / (K + a + b) - g ∧
      a / (K + a + b) - g < (a + h) / (K + a + b + h) - g := by
  have hP : 0 < K + a + b := by positivity
  have hPh : 0 < K + a + b + h := by positivity
  constructor
  · apply sub_lt_sub_right
    apply (div_lt_div_iff₀ hPh hP).mpr
    nlinarith [mul_pos ha hh]
  · apply sub_lt_sub_right
    apply (div_lt_div_iff₀ hP hPh).mpr
    nlinarith [mul_pos hh (show 0 < K + b by positivity)]

end
end MindFormal.CompanionAttention
