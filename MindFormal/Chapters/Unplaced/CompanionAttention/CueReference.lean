/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.Latency
import MindTag

/-! The matched-pool reference latency calculation in 02.14. -/

namespace MindFormal.CompanionAttention
noncomputable section

/-- 02.14.1. K includes the positive pool floor and all remaining loads,
a is the target's positive load, b the empty side's nonnegative load, and
h the positive cue increment. All three trial denominators include the
same full remaining pool. The starts are ordered and below the common
keypress threshold w, which lies below the invalid trial target; hence
all three targets are positive whenever w is nonnegative. The positive
activity rate is common. These are the explicitly held reference
targets/starts of (14.1)--(14.2), and the conclusion is their strict
keypress crossing-time order. The live native mean/median transfers need
the separate finite-run and release margins. -/
@[clause "02.14" 1]
theorem result_02_14_1 {K a b h g ν zV zN zI w : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 < h) (hν : 0 < ν)
    (hIN : zI ≤ zN) (hNV : zN ≤ zV) (hz : zV < w)
    (hw : w < a / (K + a + b + h) - g) :
    let TV := (a + h) / (K + a + b + h) - g
    let TN := a / (K + a + b) - g
    let TI := a / (K + a + b + h) - g
    TI < TN ∧ TN < TV ∧
      referenceLatency ν TV zV w < referenceLatency ν TN zN w ∧
      referenceLatency ν TN zN w < referenceLatency ν TI zI w := by
  dsimp only
  obtain ⟨hTI, hTV⟩ := cue_targets_strict (g := g) hK ha hb hh
  exact ⟨hTI, hTV,
    referenceLatency_strict hν hTV hNV hz (hw.trans hTI),
    referenceLatency_strict hν hTI hIN (hNV.trans_lt hz) hw⟩

end
end MindFormal.CompanionAttention
