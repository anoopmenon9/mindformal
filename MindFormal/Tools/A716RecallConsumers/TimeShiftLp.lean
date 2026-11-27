/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftPredictable

/-! Translation of the original predictable square-integrable rows. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration MathFin.ItoIntegralL2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bandPredMeasure_le (s H : ℝ≥0) :
    bandPredMeasure ℱ μ s H ≤ predMeasure ℱ μ (s + H) := by
  refine (@Measure.le_iff _ ℱ.predictable _ _).2 ?_
  intro S hS
  rw [bandPredMeasure, predMeasure, trim_measurableSet_eq _ hS,
    trim_measurableSet_eq _ hS]
  exact Measure.prod_mono
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc bot_le le_rfl)) le_rfl S

def bandRestrict (s H : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ (s + H)) →L[ℝ] Lp ℝ 2 (bandPredMeasure ℱ μ s H) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using bandPredMeasure_le (ℱ := ℱ) (μ := μ) s H)

theorem bandRestrict_ae (s H : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ (s + H))) :
    bandRestrict s H f =ᵐ[bandPredMeasure ℱ μ s H] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

def shiftScalar (s H : ℝ≥0) : Lp ℝ 2 (predMeasure ℱ μ (s + H)) →L[ℝ]
    Lp ℝ 2 (predMeasure (elapsedFiltration ℱ s) μ H) :=
  (@Lp.compMeasurePreservingₗᵢ _ ℝ (elapsedFiltration ℱ s).predictable 2
    (predMeasure (elapsedFiltration ℱ s) μ H) _ _ ℱ.predictable
    (bandPredMeasure ℱ μ s H) ℝ _ _ _ _ (elapsedPoint s)
    (elapsedPoint_preserving ℱ μ s H)).toContinuousLinearMap.comp (bandRestrict s H)

theorem shiftScalar_apply (s H : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ (s + H))) :
    shiftScalar s H f = @Lp.compMeasurePreserving _ ℝ
      (elapsedFiltration ℱ s).predictable 2 (predMeasure (elapsedFiltration ℱ s) μ H)
      _ _ ℱ.predictable (bandPredMeasure ℱ μ s H) (elapsedPoint s)
      (elapsedPoint_preserving ℱ μ s H) (bandRestrict s H f) := rfl

theorem elapsed_comp_ae (s H : ℝ≥0) (f : Lp ℝ 2 (bandPredMeasure ℱ μ s H)) :
    @Lp.compMeasurePreserving _ ℝ (elapsedFiltration ℱ s).predictable 2
      (predMeasure (elapsedFiltration ℱ s) μ H) _ _ ℱ.predictable
      (bandPredMeasure ℱ μ s H) (elapsedPoint s) (elapsedPoint_preserving ℱ μ s H) f
      =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H] fun p ↦ f (elapsedPoint s p) :=
  @Lp.coeFn_compMeasurePreserving _ ℝ (elapsedFiltration ℱ s).predictable 2
    (predMeasure (elapsedFiltration ℱ s) μ H) _ _ ℱ.predictable
    (bandPredMeasure ℱ μ s H) _ f (elapsedPoint_preserving ℱ μ s H)

theorem elapsed_restrict_ae (s H : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ (s + H))) :
    (fun p ↦ (bandRestrict s H f) (elapsedPoint s p))
      =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H]
        fun p ↦ f (elapsedPoint s p) := by
  exact (@MeasurePreserving.quasiMeasurePreserving _ _
    (elapsedFiltration ℱ s).predictable ℱ.predictable _ _ _
      (elapsedPoint_preserving ℱ μ s H)).ae
        (p := fun p ↦ (bandRestrict s H f) p = f p) (bandRestrict_ae s H f)

theorem shiftScalar_ae (s H : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ (s + H))) :
    shiftScalar s H f =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H]
      fun p ↦ f (elapsedPoint s p) := by
  rw [shiftScalar_apply]
  exact (elapsed_comp_ae s H (bandRestrict s H f)).trans (elapsed_restrict_ae s H f)

theorem shifted_emb_ae (s H : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ s + H)
    {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    shiftScalar s H (emb μ (s + H) (rect hab hb hF))
      =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H]
        fun p ↦ (Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (elapsedPoint s p) := by
  have hq := @MeasurePreserving.quasiMeasurePreserving _ _
    (elapsedFiltration ℱ s).predictable ℱ.predictable _ _ _
      (elapsedPoint_preserving ℱ μ s H)
  have hp := hq.ae
    ((ae_mono (bandPredMeasure_le (ℱ := ℱ) (μ := μ) s H))
      (coeFn_emb (s + H) (rect hab hb hF)))
  filter_upwards [shiftScalar_ae s H (emb μ (s + H) (rect hab hb hF)), hp] with p h1 h2
  exact h1.trans (h2.trans (congrFun (uncurry_rect hab hb hF) (elapsedPoint s p)))

end
end MindFormal.A716RecallConsumers
