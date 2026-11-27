import MindFormal.Tools.A617Judgment.Reflected
import MindFormal.Tools.A699Shared.MovingScalar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

theorem lift_eval_continuous {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (t : HorizonTime H) :
    Continuous (fun w : C(HorizonTime H, ℝ) ↦ lift hH ν w t) := by
  have he : Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦ p.1.IccExtend hH p.2) := by
    change Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦ p.1 (projIcc 0 H hH p.2))
    exact continuous_eval.comp (continuous_fst.prodMk
      ((show Continuous (projIcc 0 H hH) from continuous_projIcc).comp continuous_snd))
  have hi : Continuous (fun w : C(HorizonTime H, ℝ) ↦
      ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * w.IccExtend hH s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((by fun_prop : Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦
        ν * Real.exp (ν * p.2))).mul he) 0 t
  exact ((continuous_eval_const t).const_mul _).sub hi

theorem lift_measurable {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) : Measurable (lift hH ν) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (lift_eval_continuous hH ν t).measurable

/-- The constructed moving-target solver has exactly the reflected
integrating-factor driver used in the finite Gaussian grid. -/
theorem movingScalar_reflected {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H) (hs : 0 ≤ start)
    (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) (t : HorizonTime H) :
    movingScalar hH ν T hT start w t = Real.exp (-(ν : ℝ) * t) *
      floorReflection (A617Judgment.weightedTarget hH ν start T hT + lift hH ν w) t := by
  have he := A617Judgment.reflected_target_formula hH ν _ w T hT hw
    (movingScalar_dynamics hH ν T hT hs w) t
  rwa [movingScalar_initial hH ν T hT hs] at he

end
end MindFormal.A699Shared
