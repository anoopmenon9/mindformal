/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.GroupsWorld.TimeCut
import MindFormal.Tools.PredictableAgreement

/-! Zero extension of original stopped coefficients to a larger horizon. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {S T : ℝ≥0}

theorem pred_restrict_horizon (hST : S ≤ T) :
    (predMeasure ℱ μ T).restrict (cutSet S) = predMeasure ℱ μ S := by
  rw [predMeasure_eq_restrict, predMeasure_eq_restrict]
  exact Measure.restrict_restrict_of_subset
    (fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hST⟩, hp.2⟩)

theorem memLp_extend {F : Type*} [NormedAddCommGroup F]
    (hST : S ≤ T) {f : ℝ≥0 × Ω → F} (hf : MemLp f 2 (predMeasure ℱ μ S)) :
    MemLp ((cutSet S).indicator f) 2 (predMeasure ℱ μ T) := by
  rw [memLp_indicator_iff_restrict (measurableSet_cutSet ℱ S), pred_restrict_horizon hST]
  exact hf

def extendScalar (hST : S ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ S)) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  (memLp_extend hST (Lp.memLp f)).toLp ((cutSet S).indicator f)

theorem extendScalar_ae (hST : S ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ S)) :
    extendScalar hST f =ᵐ[predMeasure ℱ μ T] (cutSet S).indicator f :=
  (memLp_extend hST (Lp.memLp f)).coeFn_toLp

theorem horizon_extend (hST : S ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ S)) :
    horizonRestrict hST (extendScalar hST f) = f := by
  apply Lp.ext
  filter_upwards [horizonRestrict_ae hST (extendScalar hST f),
    (ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hST)) (extendScalar_ae hST f),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with p h1 h2 hp
  exact h1.trans (h2.trans (indicator_of_mem hp _))

def extendRow [Finite J] (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    OriginalRow ℱ μ T J :=
  ⟨fun j ↦ extendScalar hST (f j),
    @Memℓp.all J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) _ _⟩

theorem horizon_extendRow [Finite J] (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    horizonRow hST (extendRow hST f) = f := by
  apply Subtype.ext
  funext j
  exact horizon_extend hST (f j)

theorem cut_extendRow [Finite J] (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    restrictRow T (cutSet S) (measurableSet_cutSet ℱ S) (extendRow hST f) =
      extendRow hST f := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM (cutSet S) (measurableSet_cutSet ℱ S)
    (extendScalar hST (f j)), extendScalar_ae hST (f j)] with p hc he
  change restrictPred (cutSet S) _ (extendScalar hST (f j)) p = extendScalar hST (f j) p
  rw [hc]
  by_cases hp : p ∈ cutSet (Ω := Ω) S
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp, he, indicator_of_notMem hp]

theorem rowCont_extend [Finite J] (hB : BrownianFiltration μ ℱ B)
    (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (extendRow hST f) t ω = rowCont hB S f t ω := by
  have hc := rowCont_stopSet hB T (extendRow hST f) (isStoppingTime_const ℱ S)
  rw [← restrictRow_cut_stop, cut_extendRow] at hc
  have hh := rowCont_horizon hB hST (extendRow hST f)
  rw [horizon_extendRow] at hh
  filter_upwards [hc, hh] with ω hc hh t
  rw [hc t, hh t]
  simp only [stoppedProcess, ← WithTop.coe_min]
  rfl

end
end MindFormal.A716RecallConsumers
