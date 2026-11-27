/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A699Shared.CalibratedCurves
import MindFormal.Tools.A699Shared.ReflectedProbabilityFrom

/-! Start order for the same original reflected Brownian path. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open A699Shared

theorem reflected_start_order {z y : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (t : ℝ≥0) :
    reflectedBrownianPath z w hc t ≤ reflectedBrownianPath y w hc t := by
  change scalarOU t.coe_nonneg 0 0 z (restrictScalar t w hc) _ ≤
    scalarOU t.coe_nonneg 0 0 y (restrictScalar t w hc) _
  apply scalar_same_innovation_order t.coe_nonneg _ _ (restrictScalar t w hc) _ _
    (scalarOU_dynamics t.coe_nonneg 0 0 hz _) (scalarOU_dynamics t.coe_nonneg 0 0 (hz.trans hzy) _)
    _ (by simpa only [scalarOU_initial _ 0 0 hz,
      scalarOU_initial _ 0 0 (hz.trans hzy)] using hzy)
  intro s _ _
  simp

theorem reflected_passage_start_order {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {z y : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y)
    (H : ℝ≥0) (l : ℝ) : reflectedPassage H l z ≤ reflectedPassage H l y := by
  rw [← reflected_passage_probability hB hc hz,
    ← reflected_passage_probability hB hc (hz.trans hzy)]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t, ht, hh⟩
  exact ⟨t, ht, hh.trans (reflected_start_order hz hzy _ (hc ω) t)⟩

end
end MindFormal.A716RecallConsumers
