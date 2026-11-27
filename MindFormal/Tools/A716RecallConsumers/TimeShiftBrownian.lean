/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftPredictable

/-! All original sources after a deterministic preparation time. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def elapsedBrownian (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (j : J) (t : ℝ≥0) (ω : Ω) : ℝ := B j (s + t) ω - B j s ω

theorem elapsed_brownian (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) :
    BrownianFiltration μ (elapsedFiltration ℱ s) (elapsedBrownian B s) := by
  refine ⟨fun j ↦ ?_, fun j t ↦ ?_, ?_, fun t ↦ ?_⟩
  · refine ⟨(hB.brownian j).toIsPreBrownianReal.shift s, ?_⟩
    filter_upwards [(hB.brownian j).cont] with ω hc
    exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const
  · change StronglyMeasurable[ℱ (s + t)] (fun ω ↦ B j (s + t) ω - B j s ω)
    exact (hB.adapted j (s + t)).sub
      ((hB.adapted j s).mono (ℱ.mono le_self_add))
  · exact hB.joint_independent.comp
      (fun _ (x : ℝ≥0 → ℝ) t ↦ x (s + t) - x s) (fun _ ↦ by fun_prop)
  · simpa only [elapsedFiltration, elapsedBrownian, add_assoc,
      sub_sub_sub_cancel_right] using hB.future_independent (s + t)

end
end MindFormal.A716RecallConsumers
