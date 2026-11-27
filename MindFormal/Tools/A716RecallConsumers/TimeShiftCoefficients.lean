/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftRows
import MindFormal.Tools.PredictableAgreement

/-! Representatives of translated original coefficients and continuous rows. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld MathFin.ItoIntegralL2

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem horizon_shift_ae {s H T : ℝ≥0} (hST : s + H ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    shiftScalar s H (horizonRestrict hST f) =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H]
      fun p ↦ f (elapsedPoint s p) := by
  have hq := @MeasurePreserving.quasiMeasurePreserving _ _
    (elapsedFiltration ℱ s).predictable ℱ.predictable _ _ _
      (elapsedPoint_preserving ℱ μ s H)
  have he : (fun p ↦ (horizonRestrict hST f) (elapsedPoint s p))
      =ᵐ[predMeasure (elapsedFiltration ℱ s) μ H] fun p ↦ f (elapsedPoint s p) :=
    hq.ae (p := fun p ↦ (horizonRestrict hST f) p = f p)
      ((ae_mono (bandPredMeasure_le s H)) (horizonRestrict_ae hST f))
  exact (shiftScalar_ae s H (horizonRestrict hST f)).trans he

theorem horizon_shift_sections {s H T : ℝ≥0} (hST : s + H ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)),
      shiftScalar s H (horizonRestrict hST f) (t, ω) = f (s + t, ω) := by
  apply ae_ae_of_ae_predMeasure
    (P := fun p ↦ shiftScalar s H (horizonRestrict hST f) p = f (elapsedPoint s p))
  · exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable f).comp_measurable (elapsedPoint_predictable ℱ s)).measurable
  · exact horizon_shift_ae hST f

theorem rowCont_horizon_shift [Finite J] (hB : BrownianFiltration μ ℱ B)
    {s H T : ℝ≥0} (hST : s + H ≤ T) (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      rowCont (elapsed_brownian hB s) H (shiftRow s H (horizonRow hST f)) t ω =
        rowCont hB T f (s + t) ω - rowCont hB T f s ω := by
  filter_upwards [rowCont_shift hB s H (horizonRow hST f),
    rowCont_horizon hB hST f] with ω he hh t ht
  rw [he, min_eq_left ht, hh, hh,
    min_eq_left (show s + t ≤ s + H from add_le_add le_rfl ht),
    min_eq_left (show s ≤ s + H from le_self_add)]

end
end MindFormal.A716RecallConsumers
