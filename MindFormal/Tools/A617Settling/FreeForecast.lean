import MindFormal.Tools.A617Settling.FreeActivity
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false

/-! D4 and its forecast coefficient as measurable functionals of the
free reflected activity source. The D4 equation itself keeps its drift. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

def freeActivityPath (H : ℝ≥0) (x ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(HorizonTime (H : ℝ), ℝ) := floorReflection (freeActivityInput H x ε w)

theorem freeActivityPath_continuous (H : ℝ≥0) (x ε : ℝ) :
    Continuous (freeActivityPath H x ε) :=
  (floorReflection_continuous H).comp
    (continuous_const.add ((ContinuousMap.continuous_precomp _).const_smul ε))

def freeTraceEndpoint (H : ℝ≥0) (x r ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ :=
  Real.exp (-(H : ℝ)) * (r + ∫ t in (0 : ℝ)..(H : ℝ),
    Real.exp t * (freeActivityPath H x ε w).IccExtend H.coe_nonneg t)

theorem freeTraceEndpoint_measurable (H : ℝ≥0) (x r ε : ℝ) :
    Measurable (freeTraceEndpoint H x r ε) := by
  have hc : Continuous (fun p : C(Icc (0 : ℝ≥0) H, ℝ) × ℝ ↦
      Real.exp p.2 * (freeActivityPath H x ε p.1).IccExtend H.coe_nonneg p.2) := by
    change Continuous (fun p : C(Icc (0 : ℝ≥0) H, ℝ) × ℝ ↦
      Real.exp p.2 * freeActivityPath H x ε p.1 (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))
    exact (Real.continuous_exp.comp continuous_snd).mul (continuous_eval.comp
      (((freeActivityPath_continuous H x ε).comp continuous_fst).prodMk (by fun_prop)))
  have hm := hc.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) H))
  unfold freeTraceEndpoint
  simp_rw [intervalIntegral.integral_of_le H.coe_nonneg]
  exact measurable_const.mul (measurable_const.add hm.measurable)

def freeForecast (H : ℝ≥0) (x r ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ :=
  (freeActivityEndpoint H x ε w - 2 * freeTraceEndpoint H x r ε w -
    (freeTraceEndpoint H x r ε w)^2) / (1 + freeTraceEndpoint H x r ε w)^2

theorem freeForecast_measurable (H : ℝ≥0) (x r ε : ℝ) :
    Measurable (freeForecast H x r ε) := by
  exact (((freeActivityEndpoint_continuous H x ε).measurable.sub
    (measurable_const.mul (freeTraceEndpoint_measurable H x r ε))).sub
      ((freeTraceEndpoint_measurable H x r ε).pow_const 2)).div
    ((measurable_const.add (freeTraceEndpoint_measurable H x r ε)).pow_const 2)

end
end MindFormal.A617Settling
