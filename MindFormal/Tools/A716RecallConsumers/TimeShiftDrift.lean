/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftRows
import MindFormal.Tools.ReflectedPaths

/-! Translation of literal predictable drift rates and time-a.e. equations. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration MathFin.ItoIntegralL2

variable {Ω F : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem elapsed_time_ae {s H T : ℝ≥0} (hST : s + H ≤ T) {P : ℝ≥0 → Prop}
    (hp : ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), P t) :
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)), P (s + t) := by
  exact (time_translation s H).quasiMeasurePreserving.ae (p := P)
    ((ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc bot_le hST))) hp)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem elapsed_memLp {s H T : ℝ≥0} (hST : s + H ≤ T)
    {β : ℝ≥0 × Ω → F} (hβ : MemLp β 2 (predMeasure ℱ μ T)) :
    MemLp (β ∘ elapsedPoint s) 2 (predMeasure (elapsedFiltration ℱ s) μ H) := by
  have hle : bandPredMeasure ℱ μ s H ≤ predMeasure ℱ μ T :=
    (bandPredMeasure_le s H).trans (GroupsWorld.predMeasure_mono hST)
  exact (hβ.mono_measure hle).comp_measurePreserving (elapsedPoint_preserving ℱ μ s H)

omit mΩ in
theorem driftPath_shift {s H T : ℝ≥0} (hST : s + H ≤ T)
    (β : ℝ≥0 × Ω → F) (ω : Ω)
    (hβ : IntegrableOn (fun u ↦ β (u, ω)) (Ioc 0 T) timeMeasure)
    {t : ℝ≥0} (ht : t ≤ H) :
    driftPath (β ∘ elapsedPoint s) H t ω =
      driftPath β T (s + t) ω - driftPath β T s ω := by
  have hst : s + t ≤ T := (add_le_add le_rfl ht).trans hST
  have hs : s ≤ T := (le_self_add : s ≤ s + H).trans hST
  simp only [driftPath, min_eq_left ht, min_eq_left hst, min_eq_left hs,
    Function.comp_apply, elapsedPoint]
  have he : MeasurableEmbedding (fun u : ℝ≥0 ↦ s + u) :=
    (show Continuous (fun u : ℝ≥0 ↦ s + u) by fun_prop).measurableEmbedding
      (fun _ _ h ↦ add_left_cancel h)
  rw [(time_translation s t).integral_comp he (fun u ↦ β (u, ω))]
  have hset : Ioc (0 : ℝ≥0) (s + t) \ Ioc 0 s = Ioc s (s + t) := by
    ext u
    simp only [mem_sdiff, mem_Ioc, not_and_or, not_lt, not_le]
    constructor
    · rintro ⟨⟨hu, hut⟩, hs' | hs'⟩
      · exact False.elim ((not_le_of_gt hu) hs')
      · exact ⟨hs', hut⟩
    · intro hu
      exact ⟨⟨lt_of_le_of_lt bot_le hu.1, hu.2⟩, Or.inr hu.1⟩
  rw [← hset]
  exact setIntegral_sdiff measurableSet_Ioc
    (hβ.mono_set (Ioc_subset_Ioc le_rfl hst)) (Ioc_subset_Ioc le_rfl le_self_add)

end
end MindFormal.A716RecallConsumers
