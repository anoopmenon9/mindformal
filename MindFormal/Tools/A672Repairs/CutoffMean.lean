import MindFormal.Tools.A672Repairs.RadialIto

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

theorem stationary_time_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (H : ℝ≥0) (g : ℝ≥0 → Ω → ℝ)
    (hg : Integrable (fun z : ℝ≥0 × Ω ↦ g z.1 z.2)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ))
    (law : ∀ t ∈ Ioc 0 H,IdentDistrib (g t) (g 0) μ μ) :
    (∫ ω,∫ t in Ioc 0 H,g t ω ∂timeMeasure ∂μ)=H*(∫ ω,g 0 ω ∂μ) := by
  rw [integral_integral_swap (f:=fun ω t ↦ g t ω) hg.swap]
  calc
    _ = ∫ _t in Ioc 0 H,(∫ ω,g 0 ω ∂μ) ∂timeMeasure := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact (law t ht).integral_eq
    _ = _ := by simp [Measure.real,MathFin.ItoIntegralL2.timeMeasure_Ioc]

/-- Stationarity cancels only bounded endpoints. The stochastic term is
integrated after its genuine L2/mean-zero proof; no unbounded passage is
used. The time generator's integrability follows from the three moments. -/
theorem bounded_cutoff_mean {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : ℝ≥0) (hH : 0 < H)
    (X : ℝ≥0 → Ω → D → ℝ) (g : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hXm : ∀ t,Measurable (X t))
    (endpointLaw : IdentDistrib (X H) (X 0) μ μ)
    (hg : Integrable (fun z : ℝ≥0 × Ω ↦ g z.1 z.2)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ))
    (law : ∀ t ∈ Ioc 0 H,IdentDistrib (g t) (g 0) μ μ)
    (hZ : Integrable Z μ) (hZ0 : (∫ ω,Z ω ∂μ)=0)
    (path : ∀ᵐ ω ∂μ,radial R (X H ω)-radial R (X 0 ω)=
      (∫ t in Ioc 0 H,g t ω ∂timeMeasure)+Z ω) :
    (∫ ω,g 0 ω ∂μ)=0 := by
  have hF (t : ℝ≥0) : Integrable (fun ω ↦ radial R (X t ω)) μ :=
    (integrable_const R).mono'
      (((radial_smooth R).continuous.measurable.comp (hXm t)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (radial_bounds hR _).1]
        exact (radial_bounds hR _).2)
  have hgi : Integrable (fun ω ↦ ∫ t in Ioc 0 H,g t ω ∂timeMeasure) μ :=
    hg.swap.integral_prod_left
  have he := integral_congr_ae path
  have heF : (∫ ω,radial R (X H ω) ∂μ)=(∫ ω,radial R (X 0 ω) ∂μ) := by
    simpa only [Function.comp_def] using
      (endpointLaw.comp (radial_smooth R).continuous.measurable).integral_eq
  rw [integral_sub (hF H) (hF 0),
    heF,
    sub_self,integral_add hgi hZ,hZ0,add_zero,stationary_time_integral H g hg law] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (show (H:ℝ) ≠ 0 from
    (show (0:ℝ) < H from hH).ne')

end
end MindFormal.A672Repairs
