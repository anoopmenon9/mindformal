import MindFormal.Tools.A641Awareness.DecayCurve
import MindFormal.Tools.A641Awareness.ScalarScale

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory A641Awareness
open scoped NNReal

/-- Adding a homogeneous decay changes the initial state, without
changing the original zero-target driving control. -/
theorem curveControl_add {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (x y : C(HorizonTime H, ℝ)) (s : ℝ) :
    curveControl hH ν (x + y) s = curveControl hH ν x s + curveControl hH ν y s := by
  have hi : (∫ t in (0 : ℝ)..s, ν * (x + y).IccExtend hH t) =
      (∫ t in (0 : ℝ)..s, ν * x.IccExtend hH t) +
        ∫ t in (0 : ℝ)..s, ν * y.IccExtend hH t := by
    have he : (fun t ↦ ν * (x + y).IccExtend hH t) =
        (fun t ↦ ν * x.IccExtend hH t + ν * y.IccExtend hH t) := by
      funext t
      change ν * (x _ + y _) = ν * x _ + ν * y _
      ring
    rw [he, intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun t ↦ ν * x.IccExtend hH t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t ↦ ν * y.IccExtend hH t)).intervalIntegrable _ _)]
  unfold curveControl
  rw [hi]
  change (x _ + y _) - (x _ + y _) + _ = _
  simp only [ContinuousMap.IccExtend, ContinuousMap.coe_mk, Set.IccExtend, Function.comp_apply]
  ring

theorem curveControl_add_decay (H : ℝ≥0) (ν d : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) (s : HorizonTime (H : ℝ)) :
    curveControl H.coe_nonneg ν (x + decayCurve H ν d) s =
      curveControl H.coe_nonneg ν x s := by
  rw [curveControl_add, decayCurve_control, add_zero]

end
end MindFormal.A695LearningValue
