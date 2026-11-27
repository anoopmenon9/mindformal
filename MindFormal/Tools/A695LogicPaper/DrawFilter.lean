import MindFormal.Tools.ReflectedOU.Endpoint
import MindFormal.Tools.ContinuousSources
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The unreflected endpoint filter, used only after the complete native
stop has established clearance from the physical zero floor. -/
def endpointFilter (ν G : ℝ) (t : ℝ≥0) (w : C(ℝ≥0,ℝ)) : ℝ :=
  Real.exp (-ν*t)*ReflectedOU.integralProcess ν G (fun s w ↦ w s) t w

theorem filter_measurable (ν G : ℝ) (t : ℝ≥0) : Measurable (endpointFilter ν G t) := by
  have hc : Continuous (fun p : C(ℝ≥0,ℝ) × ℝ ↦
      ν*Real.exp (ν*p.2)*(G*(p.1 p.2.toNNReal-p.1 0))) := by fun_prop
  have hi : Measurable (fun w : C(ℝ≥0,ℝ) ↦
      ∫ s in Ioc (0 : ℝ) (t : ℝ),ν*Real.exp (ν*s)*(G*(w s.toNNReal-w 0))) :=
    hc.stronglyMeasurable.integral_prod_right'.measurable
  unfold endpointFilter ReflectedOU.integralProcess
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact measurable_const.mul ((measurable_const.mul (measurable_const.mul
    ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)))).sub hi)

/-- A Borel extension to source path coordinates. It agrees on every
continuous path; no measurability of the set of all continuous functions
inside an uncountable product is assumed. -/
theorem filter_extension (ν G : ℝ) (t : ℝ≥0) :
    ∃ F : (ℝ≥0 → ℝ) → ℝ, Measurable F ∧
      ∀ w : C(ℝ≥0,ℝ),F w=endpointFilter ν G t w := by
  let coePath : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ) := fun w ↦ w
  have heq : MeasurableSpace.comap coePath inferInstance=
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
    change MeasurableSpace.comap coePath inferInstance=borel C(ℝ≥0,ℝ)
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp,Function.comp_def,coePath]
    rw [BorelSpace.measurable_eq (α := ℝ)]
  have hm : Measurable[MeasurableSpace.comap coePath inferInstance]
      (endpointFilter ν G t) := by
    rw [heq]
    exact filter_measurable ν G t
  obtain ⟨F,hF,he⟩ := hm.exists_eq_measurable_comp
  exact ⟨F,hF,fun w ↦ (congrFun he w).symm⟩

def filteredSource (ν G : ℝ) (t : ℝ≥0) : (ℝ≥0 → ℝ) → ℝ :=
  (filter_extension ν G t).choose

theorem filteredSource_measurable (ν G : ℝ) (t : ℝ≥0) :
    Measurable (filteredSource ν G t) := (filter_extension ν G t).choose_spec.1

theorem filteredSource_continuous (ν G : ℝ) (t : ℝ≥0) (w : C(ℝ≥0,ℝ)) :
    filteredSource ν G t w=endpointFilter ν G t w :=
  (filter_extension ν G t).choose_spec.2 w

end
end MindFormal.A695LogicPaper.PrivatePaper
