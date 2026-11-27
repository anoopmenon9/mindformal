/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.GroupsWorld.ScalarHorizon
import MindFormal.Tools.BrownianRestart
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Deterministic time translation of the original integration measure. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def elapsedFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t := ℱ (s + t)
  mono' _ _ h := ℱ.mono (by simpa only [add_comm] using add_le_add_left h s)
  le' t := ℱ.le (s + t)

theorem time_translation (s H : ℝ≥0) :
    MeasurePreserving (fun t : ℝ≥0 ↦ s + t)
      (timeMeasure.restrict (Ioc 0 H)) (timeMeasure.restrict (Ioc s (s + H))) := by
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 H)) :=
    ⟨by simp only [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc s (s + H))) :=
    ⟨by simp only [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hsb : s ≤ b
  · have hp : (fun t : ℝ≥0 ↦ s + t) ⁻¹' Iic b ∩ Ioc 0 H = Ioc 0 (min H (b - s)) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨hb, ht, hH⟩
        exact ⟨ht, hH, (le_tsub_iff_right hsb).2 (by simpa only [add_comm] using hb)⟩
      · rintro ⟨ht, hH, hb⟩
        exact ⟨by simpa only [add_comm] using (le_tsub_iff_right hsb).1 hb, ht, hH⟩
    rw [hp, inter_comm (Iic b), Ioc_inter_Iic, timeMeasure_Ioc, timeMeasure_Ioc]
    congr 1
    simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_zero, sub_zero]
    have hsb' : (s : ℝ) ≤ b := hsb
    rw [NNReal.coe_sub hsb]
    rcases le_total (H : ℝ) ((b : ℝ) - s) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
  · have hp : (fun t : ℝ≥0 ↦ s + t) ⁻¹' Iic b ∩ Ioc 0 H = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro t ht
      exact hsb ((le_self_add : s ≤ s + t).trans ht.1)
    have hq : Iic b ∩ Ioc s (s + H) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro t ht
      exact hsb (ht.2.1.le.trans ht.1)
    rw [hp, hq]

end
end MindFormal.A716RecallConsumers
