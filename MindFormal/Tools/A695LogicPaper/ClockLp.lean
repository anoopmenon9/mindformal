import MindFormal.Tools.A695LogicPaper.ClockMeasure

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [SFinite μ]
    (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0)

def mappedMeasure : @Measure (ℝ≥0 × Ω) ℱ.predictable :=
  @Measure.map _ _ (filtration ℱ γ).predictable ℱ.predictable
    (calendar γ) (predMeasure (filtration ℱ γ) μ T)

omit [SFinite μ] in
include hγ in
theorem mapPreserving : @MeasurePreserving _ _ (filtration ℱ γ).predictable ℱ.predictable
    (calendar γ) (predMeasure (filtration ℱ γ) μ T) (mappedMeasure ℱ μ γ T) :=
  @MeasurePreserving.mk _ _ (filtration ℱ γ).predictable ℱ.predictable
    (calendar γ) _ _ (calendar_predictable ℱ γ hγ) rfl

def inclusion : Lp ℝ 2 (predMeasure ℱ μ (γ*T)) →L[ℝ] Lp ℝ 2 (mappedMeasure ℱ μ γ T) :=
  Lp.LpToLpOfMeasureLeSMul (c := (γ⁻¹:ℝ≥0∞)) (by simp [hγ.ne'])
    (le_of_eq (predictable_map ℱ μ γ hγ T))

/-- Predictable L2 loadings are transported by the square-root Jacobian,
with their dependence on the complete common past retained. -/
def pullLp : Lp ℝ 2 (predMeasure ℱ μ (γ*T)) →L[ℝ]
    Lp ℝ 2 (predMeasure (filtration ℱ γ) μ T) :=
  (Real.sqrt (γ:ℝ)) •
    ((@Lp.compMeasurePreservingₗᵢ (ℝ≥0 × Ω) ℝ (filtration ℱ γ).predictable
      2 (predMeasure (filtration ℱ γ) μ T) inferInstance (ℝ≥0 × Ω) ℱ.predictable
      (mappedMeasure ℱ μ γ T) ℝ inferInstance inferInstance inferInstance inferInstance
      (calendar γ) (mapPreserving ℱ μ γ hγ T)).toContinuousLinearMap.comp
      (inclusion ℱ μ γ hγ T))

theorem pullLp_ae (f : Lp ℝ 2 (predMeasure ℱ μ (γ * T))) :
    pullLp ℱ μ γ hγ T f =ᵐ[predMeasure (filtration ℱ γ) μ T]
      fun z ↦ Real.sqrt (γ:ℝ)*f (calendar γ z) := by
  have hi : inclusion ℱ μ γ hγ T f =ᵐ[mappedMeasure ℱ μ γ T] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  have hi' := (@MeasurePreserving.quasiMeasurePreserving (ℝ≥0 × Ω) (ℝ≥0 × Ω)
    (filtration ℱ γ).predictable ℱ.predictable _ _ _
    (mapPreserving ℱ μ γ hγ T)).ae hi
  have hc := @Lp.coeFn_compMeasurePreserving (ℝ≥0 × Ω) ℝ
    (filtration ℱ γ).predictable 2 (predMeasure (filtration ℱ γ) μ T) inferInstance
    (ℝ≥0 × Ω) ℱ.predictable (mappedMeasure ℱ μ γ T) (calendar γ)
    (inclusion ℱ μ γ hγ T f)
    (mapPreserving ℱ μ γ hγ T)
  have hs := Lp.coeFn_smul (Real.sqrt (γ:ℝ))
    (@Lp.compMeasurePreserving (ℝ≥0 × Ω) ℝ (filtration ℱ γ).predictable
      2 (predMeasure (filtration ℱ γ) μ T) inferInstance (ℝ≥0 × Ω) ℱ.predictable
      (mappedMeasure ℱ μ γ T) (calendar γ) (mapPreserving ℱ μ γ hγ T)
      (inclusion ℱ μ γ hγ T f))
  filter_upwards [hs,hc,hi'] with z hs hc hi
  exact hs.trans (congrArg (fun a : ℝ ↦ Real.sqrt (γ:ℝ)*a) (hc.trans hi))

end
end MindFormal.A695LogicPaper.PhysicalClock
