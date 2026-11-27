/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A699Shared.CutBrownian
import MindFormal.Tools.A716RecallConsumers.TimeShiftLp

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A predictable row on the original calendar can be read in elapsed time after a bounded
stopping cut. The elapsed predictable measure pulled back to the calendar is dominated by the
original predictable measure on any interval containing the shifted window. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration A699Shared
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))

/-- The original point at a given elapsed time after the cut. -/
def calendarPoint (τ : Ω → ℝ≥0) (p : ℝ≥0 × Ω) : ℝ≥0 × Ω := (τ p.2 + p.1, p.2)

/-- When a fixed date has passed, information from that date is known at the cut. -/
private theorem date_known {π : Ω → ℝ≥0}
    (hπ : IsStoppingTime ℱ (fun ω ↦ (π ω : WithTop ℝ≥0))) {a : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) : MeasurableSet[hπ.measurableSpace] (F ∩ {ω | a ≤ π ω}) := by
  have hc := isStoppingTime_const (Ω := Ω) ℱ a
  have hcF : MeasurableSet[hc.measurableSpace] F := by
    refine ⟨le_iSup ℱ a _ hF, fun t ↦ ?_⟩
    change MeasurableSet[ℱ t] (F ∩ {ω : Ω | (a : WithTop ℝ≥0) ≤ t})
    by_cases h : a ≤ t
    · simpa only [WithTop.coe_le_coe, h, Set.ofPred_true, Set.inter_univ] using ℱ.mono h _ hF
    · have he : {ω : Ω | (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, WithTop.coe_le_coe, h, mem_empty_iff_false]
      rw [he, inter_empty]
      exact @MeasurableSet.empty Ω (ℱ t)
  have h := hc.measurableSet_inter_le hπ F hcF
  simp only [WithTop.coe_le_coe] at h
  exact (hc.min hπ).measurableSpace_mono hπ (fun ω ↦ min_le_right _ _) _ h

/-- The elapsed date `a`, on the event `F` known by the original date `a`. -/
def elapsedDate (τ : Ω → ℝ≥0) (a : ℝ≥0) (F : Set Ω) (ω : Ω) : WithTop ℝ≥0 :=
  if ω ∈ F then ((a - τ ω : ℝ≥0) : WithTop ℝ≥0) else ⊤

theorem elapsedDate_stopping {F : Set Ω} {a : ℝ≥0} (hF : MeasurableSet[ℱ a] F) :
    IsStoppingTime (cutFiltration hτ) (elapsedDate τ a F) := by
  intro s
  have hset : {ω | elapsedDate τ a F ω ≤ (s : WithTop ℝ≥0)} = F ∩ {ω | a ≤ τ ω + s} := by
    ext ω
    by_cases hw : ω ∈ F
    · simp only [mem_ofPred_eq, elapsedDate, hw, ite_true, WithTop.coe_le_coe,
        mem_inter_iff, true_and, tsub_le_iff_right, add_comm]
    · simp only [mem_ofPred_eq, elapsedDate, hw, ite_false, top_le_iff, WithTop.coe_ne_top,
        mem_inter_iff, false_and]
  rw [hset]
  exact date_known (cut_add_stopping hτ s) hF

theorem calendarPoint_predictable :
    @Measurable _ _ (cutFiltration hτ).predictable ℱ.predictable (calendarPoint τ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (cutFiltration hτ).predictable
  change @Measurable _ _ _ (MeasurableSpace.generateFrom _) _
  apply measurable_generateFrom
  rintro S (⟨F, hF, rfl⟩ | ⟨a, F, hF, rfl⟩)
  · have hknown := date_known hτ hF
    have hzero := hτ.measurableSet_le' (0 : ℝ≥0)
    simp only [WithTop.coe_le_coe, nonpos_iff_eq_zero] at hzero
    have h : MeasurableSet[(cutFiltration hτ) 0] (F ∩ {ω | τ ω = 0}) := by
      rw [cutFiltration_zero]
      simpa only [bot_le, Set.ofPred_true, Set.inter_univ] using hknown.inter hzero
    have he : calendarPoint τ ⁻¹' ({⊥} ×ˢ F) = {0} ×ˢ (F ∩ {ω | τ ω = 0}) := by
      ext ⟨s, ω⟩
      simp [calendarPoint, add_eq_zero, and_left_comm, and_comm]
    rw [he]
    exact measurableSet_predictable_singleton_bot_prod h
  · have hk := date_known hτ hF
    have hx : MeasurableSet[hτ.measurableSpace] {ω | a < τ ω} := by
      have h := (hτ.measurableSet_le' a).compl
      simpa only [Set.compl_ofPred, WithTop.coe_le_coe, not_le] using h
    have hzero : MeasurableSet[(cutFiltration hτ) 0] (F ∩ {ω | a < τ ω}) := by
      rw [cutFiltration_zero]
      convert hk.inter hx using 1
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    have he : calendarPoint τ ⁻¹' (Ioi a ×ˢ F) =
        (stopSet (elapsedDate τ a F))ᶜ ∪ ({0} ×ˢ (F ∩ {ω | a < τ ω})) := by
      ext ⟨s, ω⟩
      by_cases hw : ω ∈ F
      · rcases eq_or_lt_of_le (show 0 ≤ s from zero_le) with rfl | hs
        · simp [calendarPoint, elapsedDate, stopSet, hw]
        · simp only [mem_preimage, calendarPoint, mem_prod, mem_Ioi, hw, and_true, mem_union,
            mem_compl_iff, stopSet, mem_ofPred_eq, elapsedDate, ite_true, WithTop.coe_le_coe,
            not_le, mem_singleton_iff, hs.ne', false_and, or_false]
          by_cases h : τ ω ≤ a
          · rw [add_comm]
            exact (tsub_lt_iff_right h (c := s)).symm
          · have h' := lt_of_not_ge h
            rw [tsub_eq_zero_of_le h'.le]
            exact iff_of_true (h'.trans_le le_self_add) hs
      · simp [calendarPoint, elapsedDate, stopSet, hw]
    rw [he]
    exact (measurableSet_stopSet (elapsedDate_stopping hτ hF)).compl.union
      (measurableSet_predictable_singleton_bot_prod hzero)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev shiftedMeasure (H : ℝ≥0) : @Measure (ℝ≥0 × Ω) ℱ.predictable :=
  @Measure.map _ _ (cutFiltration hτ).predictable ℱ.predictable
    (calendarPoint τ) (predMeasure (cutFiltration hτ) μ H)

theorem shiftedMeasure_le {H T : ℝ≥0} (hbound : ∀ ω, τ ω + H ≤ T) :
    shiftedMeasure (μ := μ) hτ H ≤ predMeasure ℱ μ T := by
  have hm := calendarPoint_predictable hτ
  refine (@Measure.le_iff _ ℱ.predictable _ _).2 ?_
  intro S hS
  have hs := ℱ.predictable_le_prod _ hS
  have hp := (cutFiltration hτ).predictable_le_prod _ (hm hS)
  rw [shiftedMeasure, Measure.map_apply hm hS, predMeasure, predMeasure,
    trim_measurableSet_eq _ (hm hS), trim_measurableSet_eq _ hS,
    Measure.prod_apply_symm hp, Measure.prod_apply_symm hs]
  apply lintegral_mono
  intro ω
  let Sω := (fun t : ℝ≥0 ↦ (t, ω)) ⁻¹' S
  have hsω : MeasurableSet Sω := (measurable_id.prodMk measurable_const) hs
  have hshift := A716RecallConsumers.time_translation (τ ω) H
  exact (hshift.measure_preimage hsω.nullMeasurableSet).le.trans
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc zero_le (hbound ω)) Sω)

/-- Translation of the original predictable square-integrable coefficient. -/
def shiftedScalar {H T : ℝ≥0} (hbound : ∀ ω, τ ω + H ≤ T) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure (cutFiltration hτ) μ H) :=
  let hp : @MeasurePreserving _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) (predMeasure (cutFiltration hτ) μ H) (shiftedMeasure hτ H) :=
    @MeasurePreserving.mk _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) (predMeasure (cutFiltration hτ) μ H) (shiftedMeasure hτ H)
      (calendarPoint_predictable hτ) rfl
  (@Lp.compMeasurePreservingₗᵢ _ ℝ (cutFiltration hτ).predictable 2
    (predMeasure (cutFiltration hτ) μ H) _ _ ℱ.predictable (shiftedMeasure hτ H) ℝ _ _ _ _
    (calendarPoint τ) hp).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
      (by simpa only [one_smul] using shiftedMeasure_le hτ hbound))

set_option maxHeartbeats 1000000 in
-- Elaborating the two ambient predictable measures requires unfolding the Lp compositions.
theorem shiftedScalar_ae {H T : ℝ≥0} (hbound : ∀ ω, τ ω + H ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    shiftedScalar hτ hbound f =ᵐ[predMeasure (cutFiltration hτ) μ H]
      fun p ↦ f (calendarPoint τ p) := by
  let hp : @MeasurePreserving _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) (predMeasure (cutFiltration hτ) μ H) (shiftedMeasure hτ H) :=
    @MeasurePreserving.mk _ _ (cutFiltration hτ).predictable ℱ.predictable
      (calendarPoint τ) (predMeasure (cutFiltration hτ) μ H) (shiftedMeasure hτ H)
      (calendarPoint_predictable hτ) rfl
  let hle : shiftedMeasure (μ := μ) hτ H ≤ (1 : ℝ≥0) • predMeasure ℱ μ T := by
    simpa only [one_smul] using shiftedMeasure_le hτ hbound
  have ha := Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : ((1 : ℝ≥0) : ℝ≥0∞) ≠ ∞) hle f
  let g := Lp.LpToLpOfMeasureLeSMul (by simp : ((1 : ℝ≥0) : ℝ≥0∞) ≠ ∞) hle f
  change @Lp.compMeasurePreserving _ ℝ (cutFiltration hτ).predictable 2
    (predMeasure (cutFiltration hτ) μ H) _ _ ℱ.predictable (shiftedMeasure hτ H)
    (calendarPoint τ) hp g =ᵐ[predMeasure (cutFiltration hτ) μ H] fun p ↦ f (calendarPoint τ p)
  have hcomp := @Lp.coeFn_compMeasurePreserving _ ℝ (cutFiltration hτ).predictable 2
    (predMeasure (cutFiltration hτ) μ H) _ _ ℱ.predictable (shiftedMeasure hτ H) _ g hp
  have hp' := @MeasurePreserving.quasiMeasurePreserving _ _ (cutFiltration hτ).predictable
    ℱ.predictable _ _ _ hp
  exact hcomp.trans (hp'.ae (p := fun p ↦ g p = f p) ha)

end
end MindFormal.A1553NativeStopping
