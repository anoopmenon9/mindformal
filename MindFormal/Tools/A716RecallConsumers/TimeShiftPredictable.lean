/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftMeasure

/-! Predictable time translation on the original probability space. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration MathFin.ItoIntegralL2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def elapsedPoint (s : ℝ≥0) (p : ℝ≥0 × Ω) : ℝ≥0 × Ω := (s + p.1, p.2)

theorem elapsedPoint_predictable (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    @Measurable _ _ (elapsedFiltration ℱ s).predictable ℱ.predictable (elapsedPoint s) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (elapsedFiltration ℱ s).predictable
  change @Measurable _ _ _ (MeasurableSpace.generateFrom _) _
  apply measurable_generateFrom
  rintro S (⟨F, hF, rfl⟩ | ⟨a, F, hF, rfl⟩)
  · by_cases hs : s = 0
    · subst s
      have hF' : MeasurableSet[elapsedFiltration ℱ 0 0] F := by
        change MeasurableSet[ℱ (0 + 0)] F
        convert hF using 1
        norm_num
      have he : elapsedPoint (Ω := Ω) 0 = id := by
        funext p
        simp only [elapsedPoint, zero_add, Prod.mk.eta, id_eq]
      rw [he, preimage_id]
      exact measurableSet_predictable_singleton_bot_prod hF'
    · have he : elapsedPoint s ⁻¹' ({⊥} ×ˢ F) = ∅ := by
        ext p
        simp only [mem_preimage, elapsedPoint, mem_prod, mem_singleton_iff,
          NNReal.bot_eq_zero, mem_empty_iff_false, iff_false, not_and]
        intro hp _
        exact hs (le_antisymm (hp ▸ le_self_add) bot_le)
      rw [he]
      exact MeasurableSet.empty
  · by_cases hsa : s ≤ a
    · have hF' : MeasurableSet[elapsedFiltration ℱ s (a - s)] F := by
        change MeasurableSet[ℱ (s + (a - s))] F
        rw [add_tsub_cancel_of_le hsa]
        exact hF
      have he : elapsedPoint s ⁻¹' (Ioi a ×ˢ F) = Ioi (a - s) ×ˢ F := by
        ext p
        simp only [mem_preimage, elapsedPoint, mem_prod, mem_Ioi]
        exact and_congr_left (fun _ ↦ by
          simpa only [add_comm] using (tsub_lt_iff_right hsa : a - s < p.1 ↔ a < p.1 + s).symm)
      rw [he]
      exact measurableSet_predictable_Ioi_prod hF'
    · have has : a < s := lt_of_not_ge hsa
      have hF' : MeasurableSet[elapsedFiltration ℱ s 0] F := by
        change MeasurableSet[ℱ (s + 0)] F
        rw [add_zero]
        exact ℱ.mono has.le _ hF
      have he : elapsedPoint s ⁻¹' (Ioi a ×ˢ F) =
          ({0} ×ˢ F) ∪ (Ioi 0 ×ˢ F) := by
        ext p
        simp only [mem_preimage, elapsedPoint, mem_prod, mem_Ioi,
          mem_union, mem_singleton_iff]
        constructor
        · intro h
          rcases eq_or_lt_of_le (show 0 ≤ p.1 from bot_le) with hz | hz
          · exact Or.inl ⟨hz.symm, h.2⟩
          · exact Or.inr ⟨hz, h.2⟩
        · rintro (h | h) <;> exact ⟨has.trans_le le_self_add, h.2⟩
      rw [he]
      exact (measurableSet_predictable_singleton_bot_prod hF').union
        (measurableSet_predictable_Ioi_prod hF')

def bandPredMeasure (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (s H : ℝ≥0) :
    @Measure (ℝ≥0 × Ω) ℱ.predictable :=
  ((timeMeasure.restrict (Ioc s (s + H))).prod μ).trim ℱ.predictable_le_prod

theorem elapsedPoint_preserving (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    [SFinite μ] (s H : ℝ≥0) :
    @MeasurePreserving _ _ (elapsedFiltration ℱ s).predictable ℱ.predictable
      (elapsedPoint s) (predMeasure (elapsedFiltration ℱ s) μ H)
      (bandPredMeasure ℱ μ s H) := by
  have hp := (time_translation s H).prod (MeasurePreserving.id μ)
  have hm := elapsedPoint_predictable ℱ s
  refine @MeasurePreserving.mk _ _ (elapsedFiltration ℱ s).predictable ℱ.predictable
    (elapsedPoint s) (predMeasure (elapsedFiltration ℱ s) μ H)
    (bandPredMeasure ℱ μ s H) hm ?_
  refine @Measure.ext _ ℱ.predictable _ _ ?_
  intro S hS
  rw [Measure.map_apply hm hS, predMeasure, bandPredMeasure,
    trim_measurableSet_eq _ (hm hS), trim_measurableSet_eq _ hS]
  exact hp.measure_preimage (ℱ.predictable_le_prod _ hS).nullMeasurableSet

end
end MindFormal.A716RecallConsumers
