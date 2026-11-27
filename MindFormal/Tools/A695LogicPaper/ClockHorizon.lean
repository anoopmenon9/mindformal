import MindFormal.Tools.GroupsWorld.RowHorizon
import MindFormal.Tools.ReflectedProcess

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockHorizon
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω J E : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ae_sections {H : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (h : ∀ᵐ z ∂predMeasure ℱ μ H, P z) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H), P (t,ω) := by
  have hp : ∀ᵐ z ∂(MathFin.ItoIntegralCLM.timeMeasure_T H).prod μ, P z :=
    ae_of_ae_trim ℱ.predictable_le_prod h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

theorem lift_time {S T : ℝ≥0} (hST : S ≤ T) {P : ℝ≥0 → Prop}
    (h : ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 S), P t) :
    ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T), t ∈ Ioc 0 S → P t := by
  apply (ae_restrict_iff' measurableSet_Ioc).mp
  rwa [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hST)]

def cut (S : ℝ≥0) : Set (ℝ≥0 × Ω) := Ioc 0 S ×ˢ univ

theorem cut_measurable (S : ℝ≥0) : MeasurableSet[ℱ.predictable] (cut (Ω := Ω) S) :=
  measurableSet_cutSet ℱ S

theorem pred_restrict {S T : ℝ≥0} (hST : S ≤ T) :
    (predMeasure ℱ μ T).restrict (cut S)=predMeasure ℱ μ S := by
  rw [predMeasure_eq_restrict,predMeasure_eq_restrict,
    Measure.restrict_restrict (cut_measurable (ℱ := ℱ) S)]
  congr 1
  exact inter_eq_left.mpr (prod_mono (Ioc_subset_Ioc_right hST) Subset.rfl)

omit [NormedSpace ℝ E] in
/-- Extend an actual stopped integrand by zero. The extension has exactly
the old energy and does not assert global square integrability. -/
theorem memLp_extend {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 × Ω → E}
    (hf : MemLp f 2 (predMeasure ℱ μ S)) :
    MemLp ((cut S).indicator f) 2 (predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [memLp_indicator_iff_restrict (cut_measurable (ℱ := ℱ) S),pred_restrict hST]
  exact hf

def extendLp {S T : ℝ≥0} (hST : S ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ S)) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  (memLp_extend hST (Lp.memLp f)).toLp ((cut S).indicator f)

theorem extendLp_ae {S T : ℝ≥0} (hST : S ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ S)) :
    extendLp hST f =ᵐ[predMeasure ℱ μ T] (cut S).indicator f :=
  (memLp_extend hST (Lp.memLp f)).coeFn_toLp

def extendRow {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    OriginalRow ℱ μ T J :=
  ⟨fun j ↦ extendLp hST (f j),
    @Memℓp.all J (fun _ ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) inferInstance _⟩

theorem restrict_extend {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    horizonRow hST (extendRow hST f)=f := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [horizonRestrict_ae hST (extendLp hST (f j)),
    (ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hST)) (extendLp_ae hST (f j)),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z hr he hz
  exact hr.trans (he.trans (indicator_of_mem hz _))

theorem extend_stopped {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    restrictRow T (stopSet (fun _ : Ω ↦ (S:WithTop ℝ≥0)))
      (measurableSet_stopSet (isStoppingTime_const ℱ S)) (extendRow hST f)=extendRow hST f := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM _
      (measurableSet_stopSet (isStoppingTime_const ℱ S)) (extendRow hST f j),
    extendLp_ae hST (f j)] with z hr he
  change restrictPred _ _ (extendRow hST f j) z=extendRow hST f j z
  rw [hr]
  by_cases hz : z ∈ stopSet (fun _ : Ω ↦ (S:WithTop ℝ≥0))
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    change 0=extendLp hST (f j) z
    rw [he]
    symm
    apply indicator_of_notMem
    intro hc
    apply hz
    simpa only [stopSet,mem_ofPred_eq,WithTop.coe_le_coe] using hc.1.2

/-- The extended original-source integral is literally the old one at
all times, including after its old horizon. -/
theorem rowCont_extend {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {S T : ℝ≥0} (hST : S ≤ T) (f : OriginalRow ℱ μ S J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (extendRow hST f) t ω=rowCont hB S f t ω := by
  have hs := rowCont_stopSet hB T (extendRow hST f) (isStoppingTime_const ℱ S)
  rw [extend_stopped hST f] at hs
  have hh := rowCont_horizon hB hST (extendRow hST f)
  rw [restrict_extend hST f] at hh
  have e (t s : ℝ≥0) : (min (t:WithTop ℝ≥0) s).untopA=min t s := by
    rw [← WithTop.coe_min]
    rfl
  filter_upwards [hs,hh] with ω hs hh t
  exact (show rowCont hB T (extendRow hST f) t ω=
    rowCont hB T (extendRow hST f) (min t S) ω from by
      simpa only [stoppedProcess,e] using hs t).trans
      (hh t).symm

end
end MindFormal.A695LogicPaper.ClockHorizon
