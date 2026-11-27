import MindFormal.Tools.A695LogicPaper.PhysicalClock
import MindFormal.Tools.ItoFiltration

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.PhysicalClock
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MathFin.ItoIntegralCLM (timeMeasure_T)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def calendar (γ : ℝ≥0) (z : ℝ≥0 × Ω) : ℝ≥0 × Ω := (γ*z.1,z.2)

theorem calendar_measurable (γ : ℝ≥0) : Measurable (calendar (Ω := Ω) γ) := by
  unfold calendar
  fun_prop

/-- The deterministic calendar map carries the predictable sigma-algebra,
including the entering information at time zero. -/
theorem calendar_predictable (ℱ : Filtration ℝ≥0 mΩ) (γ : ℝ≥0) (hγ : 0 < γ) :
    @Measurable _ _ (filtration ℱ γ).predictable ℱ.predictable (calendar γ) := by
  rw [measurable_iff_comap_le]
  apply MeasurableSpace.comap_le_iff_le_map.mpr
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet[(filtration ℱ γ).predictable]
      ((calendar γ) ⁻¹' ({0} ×ˢ A))
    have he : (calendar γ) ⁻¹' ({0} ×ˢ A) = ({0} ×ˢ A) := by
      ext z
      simp [calendar,hγ.ne']
    rw [he]
    apply measurableSet_predictable_singleton_bot_prod
    change MeasurableSet[ℱ (γ*0)] A
    rw [mul_zero]
    exact hA
  · intro a A hA
    change MeasurableSet[(filtration ℱ γ).predictable]
      ((calendar γ) ⁻¹' (Ioi a ×ˢ A))
    have he : (calendar γ) ⁻¹' (Ioi a ×ˢ A) = (Ioi (a/γ) ×ˢ A) := by
      ext z
      simp only [mem_preimage,calendar,mem_prod,mem_Ioi]
      rw [div_lt_iff₀ hγ,mul_comm z.1 γ]
    rw [he]
    apply measurableSet_predictable_Ioi_prod
    change MeasurableSet[ℱ (γ*(a/γ))] A
    rw [mul_div_cancel₀ _ hγ.ne']
    exact hA

theorem time_Iic (T a : ℝ≥0) :
    timeMeasure_T T (Iic a) = ENNReal.ofReal ((min T a : ℝ≥0):ℝ) := by
  rw [timeMeasure_T,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic]
  simp only [MathFin.ItoIntegralL2.timeMeasure_Ioc,NNReal.coe_zero,sub_zero]

/-- The entire finite physical time measure has the exact Jacobian. -/
theorem time_map (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) :
    Measure.map (fun t : ℝ≥0 ↦ γ*t) (timeMeasure_T T) =
      (γ⁻¹:ℝ≥0∞) • timeMeasure_T (γ*T) := by
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    preimage_const_mul_Iic₀ a hγ,time_Iic,Measure.smul_apply,time_Iic]
  have he : min T (a/γ) = min (γ*T) a/γ := by
    by_cases ht : T ≤ a/γ
    · have ht' : γ*T ≤ a := by
        rw [mul_comm]
        exact (le_div_iff₀ hγ).mp ht
      rw [min_eq_left ht,min_eq_left ht',mul_div_cancel_left₀ _ hγ.ne']
    · have ht' : a ≤ γ*T := by
        rw [mul_comm]
        exact (div_le_iff₀ hγ).mp (le_of_not_ge ht)
      rw [min_eq_right (le_of_not_ge ht),min_eq_right ht']
  rw [he]
  simp only [ENNReal.ofReal_coe_nnreal,smul_eq_mul]
  change ((min (γ*T) a/γ : ℝ≥0):ℝ≥0∞) = _
  rw [ENNReal.coe_div]
  · simp only [div_eq_mul_inv,mul_comm]
  · exact hγ.ne'

/-- Product time and sample measure retain the same ground and Jacobian. -/
theorem product_map (μ : Measure Ω) [SFinite μ] (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) :
    Measure.map (calendar γ) ((timeMeasure_T T).prod μ) =
      (γ⁻¹:ℝ≥0∞) • ((timeMeasure_T (γ*T)).prod μ) := by
  have hm := Measure.map_prod_map (timeMeasure_T T) μ
    (show Measurable (fun t : ℝ≥0 ↦ γ*t) by fun_prop) measurable_id
  change Measure.map (Prod.map (fun t : ℝ≥0 ↦ γ*t) id) _ = _
  simpa only [Measure.map_id,time_map γ hγ,Measure.prod_smul_left] using hm.symm

/-- The original predictable L2 measure transforms on every finite window. -/
theorem predictable_map (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [SFinite μ]
    (γ : ℝ≥0) (hγ : 0 < γ) (T : ℝ≥0) :
    @Measure.map _ _ (filtration ℱ γ).predictable ℱ.predictable
      (calendar γ) (ItoFiltration.predMeasure (filtration ℱ γ) μ T) =
      (γ⁻¹:ℝ≥0∞) • ItoFiltration.predMeasure ℱ μ (γ*T) := by
  apply @Measure.ext (ℝ≥0 × Ω) ℱ.predictable
  intro A hA
  rw [Measure.map_apply (calendar_predictable ℱ γ hγ) hA,
    ItoFiltration.predMeasure,trim_measurableSet_eq _
      ((calendar_predictable ℱ γ hγ) hA),Measure.smul_apply,
    ItoFiltration.predMeasure,trim_measurableSet_eq _ hA]
  have h := congrArg (fun ν : Measure (ℝ≥0 × Ω) ↦ ν A) (product_map μ γ hγ T)
  rwa [Measure.map_apply (calendar_measurable γ) (ℱ.predictable_le_prod A hA),
    Measure.smul_apply] at h

end
end MindFormal.A695LogicPaper.PhysicalClock
