/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftRectangles
import MindFormal.Tools.A716RecallConsumers.TimeShiftBrownian
import MindFormal.Tools.GroupsWorld.RowMaximal

/-! Deterministic translation of the original Itô integral, proved on
predictable rectangles and extended by square-integrable density. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem elapsed_min {s a : ℝ≥0} (hsa : s ≤ a) (t : ℝ≥0) :
    s + min (a - s) t = min a (s + t) := by
  rw [add_min, add_tsub_cancel_of_le hsa]

theorem itoAt_shift (hB : BrownianFiltration μ ℱ B) (j : J) (s H t : ℝ≥0) :
    (itoAt (elapsed_brownian hB s) j H t).comp (shiftScalar s H) =
      itoAt hB j (s + H) (s + t) - itoAt hB j (s + H) s := by
  apply clm_ext_rect
  intro a b hab hb F hF
  simp only [ContinuousLinearMap.comp_apply, sub_apply]
  by_cases hbs : b ≤ s
  · rw [shiftScalar_rect_zero s H hab hb hbs hF, map_zero]
    apply Lp.ext
    filter_upwards [itoAt_rect hB j hab hb hF (s + t),
      itoAt_rect hB j hab hb hF s,
      Lp.coeFn_zero ℝ 2 μ,
      Lp.coeFn_sub (itoAt hB j (s + H) (s + t) (emb μ (s + H) (rect hab hb hF)))
        (itoAt hB j (s + H) s (emb μ (s + H) (rect hab hb hF)))] with ω h1 h2 hz hd
    rw [hz, hd]
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [h1, h2, min_eq_left (hbs.trans le_self_add),
      min_eq_left ((hab.trans hbs).trans le_self_add), min_eq_left hbs,
      min_eq_left (hab.trans hbs), sub_self]
  · have hsb : s ≤ b := le_of_lt (lt_of_not_ge hbs)
    by_cases hsa : s ≤ a
    · rw [shiftScalar_rect_right s H hab hb hsa hF]
      apply Lp.ext
      filter_upwards [itoAt_rect (elapsed_brownian hB s) j
          (tsub_le_tsub_right hab s)
          (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
          (elapsed_known hsa hF) t,
        itoAt_rect hB j hab hb hF (s + t), itoAt_rect hB j hab hb hF s,
        Lp.coeFn_sub (itoAt hB j (s + H) (s + t) (emb μ (s + H) (rect hab hb hF)))
          (itoAt hB j (s + H) s (emb μ (s + H) (rect hab hb hF)))] with ω h0 h1 h2 hd
      rw [h0, hd]
      simp only [Pi.sub_apply]
      rw [h1, h2]
      by_cases hw : ω ∈ F
      · simp only [indicator_of_mem hw, elapsedBrownian, elapsed_min hsb,
          elapsed_min hsa, min_eq_right hsb, min_eq_right hsa]
        ring
      · simp only [indicator_of_notMem hw, sub_self]
    · have has : a < s := lt_of_not_ge hsa
      rw [shiftScalar_rect_cross s H hab hb has hF]
      apply Lp.ext
      filter_upwards [itoAt_rect (elapsed_brownian hB s) j (show 0 ≤ b - s from bot_le)
          (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
          (elapsed_known_zero has.le hF) t,
        itoAt_rect hB j hab hb hF (s + t), itoAt_rect hB j hab hb hF s,
        Lp.coeFn_sub (itoAt hB j (s + H) (s + t) (emb μ (s + H) (rect hab hb hF)))
          (itoAt hB j (s + H) s (emb μ (s + H) (rect hab hb hF)))] with ω h0 h1 h2 hd
      rw [h0, hd]
      simp only [Pi.sub_apply]
      rw [h1, h2]
      by_cases hw : ω ∈ F
      · simp only [indicator_of_mem hw, elapsedBrownian, elapsed_min hsb,
          min_eq_left (show a ≤ s + t from has.le.trans le_self_add),
          min_eq_left has.le, min_eq_right hsb, min_eq_left (show 0 ≤ t from bot_le), add_zero]
        ring
      · simp only [indicator_of_notMem hw, sub_self]

end
end MindFormal.A716RecallConsumers
