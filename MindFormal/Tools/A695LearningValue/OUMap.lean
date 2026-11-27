import MindFormal.Tools.A695LearningValue.OULinear

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

/-- The reflected path map is continuous in the compact uniform norm. -/
theorem reflection_continuous (H : ℝ) : Continuous (@floorReflection H) := by
  apply (show LipschitzWith 2 (@floorReflection H) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Real.dist_eq]
  apply floorReflection_error f g t (dist_nonneg (x := f) (y := g))
  intro s hs
  simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) s

theorem lift_measurable {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) : Measurable (lift hH ν) := by
  have hc : Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦
      ν*Real.exp (ν*p.2)*p.1.IccExtend hH p.2) := by
    change Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦
      ν*Real.exp (ν*p.2)*p.1 (Set.projIcc 0 H hH p.2))
    exact (by fun_prop : Continuous (fun p : C(HorizonTime H, ℝ) × ℝ ↦
      ν*Real.exp (ν*p.2))).mul
      (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hm := hc.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  change Measurable (fun w : C(HorizonTime H, ℝ) ↦ Real.exp (ν*t)*w t-_)
  simp_rw [intervalIntegral.integral_of_le t.2.1]
  exact (measurable_const.mul (ContinuousMap.measurable_eval t)).sub hm.measurable

def realTime (H : ℝ≥0) : C(HorizonTime (H : ℝ), Icc (0 : ℝ≥0) H) :=
  ⟨fun t ↦ ⟨⟨t,t.2.1⟩,bot_le,t.2.2⟩,by fun_prop⟩

def ouInput (H : ℝ≥0) (a γ : ℝ) (v : C(HorizonTime (H : ℝ), ℝ))
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) : C(HorizonTime (H : ℝ), ℝ) :=
  ContinuousMap.const _ a+lift H.coe_nonneg 1 (γ • w.comp (realTime H)+v)

def ouPath (H : ℝ≥0) (a γ : ℝ) (v : C(HorizonTime (H : ℝ), ℝ))
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) : C(HorizonTime (H : ℝ), ℝ) :=
  decay 1 (floorReflection (ouInput H a γ v w))

theorem ouPath_measurable (H : ℝ≥0) (a γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) : Measurable (ouPath H a γ v) := by
  have hw : Measurable (fun w : C(Icc (0 : ℝ≥0) H, ℝ) ↦
      γ • w.comp (realTime H)+v) := by
    exact ((ContinuousMap.continuous_precomp _).const_smul γ).measurable.add measurable_const
  have hu : Measurable (ouInput H a γ v) :=
    measurable_const.add ((lift_measurable H.coe_nonneg 1).comp hw)
  have hf := (reflection_continuous (H : ℝ)).measurable.comp hu
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.mul ((ContinuousMap.measurable_eval t).comp hf)

end
end MindFormal.A695LearningValue
