import MindFormal.Tools.A695LearningValue.OUMap
import MindFormal.Tools.A695LearningValue.PassageLinearLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

def centerPath (H : ℝ≥0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    C(Icc (0 : ℝ≥0) H, ℝ) :=
  w-ContinuousMap.const _ (w ⟨0,bot_le,bot_le⟩)

theorem centerPath_continuous (H : ℝ≥0) : Continuous (centerPath H) :=
  continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const _))

theorem center_linear (H : ℝ≥0) (θ : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    centerPath H (w+linearPath H θ)=centerPath H w+linearPath H θ := by
  ext t
  simp only [centerPath,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.const_apply,linearPath,ContinuousMap.coe_mk,NNReal.coe_zero,mul_zero,add_zero]
  ring

def centeredOU (H : ℝ≥0) (a γ : ℝ) (v : C(HorizonTime (H : ℝ), ℝ))
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) : C(HorizonTime (H : ℝ), ℝ) :=
  ouPath H a γ v (centerPath H w)

theorem centeredOU_measurable (H : ℝ≥0) (a γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) : Measurable (centeredOU H a γ v) :=
  (ouPath_measurable H a γ v).comp (centerPath_continuous H).measurable

theorem centeredOU_initial (H : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) (hv : v ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    centeredOU H a γ v w ⟨0,le_rfl,H.coe_nonneg⟩=a := by
  have hu : ouInput H a γ v (centerPath H w) ⟨0,le_rfl,H.coe_nonneg⟩=a := by
    unfold ouInput
    simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,lift_zero,
      ContinuousMap.smul_apply,ContinuousMap.comp_apply,smul_eq_mul]
    change a+(γ*(w ⟨0,bot_le,bot_le⟩-w ⟨0,bot_le,bot_le⟩)+v _)=a
    rw [hv]
    ring
  unfold centeredOU ouPath
  change Real.exp (-1*(0 : ℝ))*floorReflection _ ⟨0,le_rfl,H.coe_nonneg⟩=a
  rw [(floorReflection_initial H.coe_nonneg _ (hu.symm ▸ ha)).2,hu]
  simp

theorem ouInput_linear_shift (H : ℝ≥0) (a γ θ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ))
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (t : HorizonTime (H : ℝ)) :
    ouInput H a γ v (w+linearPath H θ) t=
      ouInput H a γ v w t+γ*θ*(Real.exp (t : ℝ)-1) := by
  have he : γ • (w+linearPath H θ).comp (realTime H)+v=
      (γ • w.comp (realTime H)+v)+(γ*θ) • timePath H := by
    ext s
    change γ*(w (realTime H s)+θ*(s : ℝ))+v s=
      (γ*w (realTime H s)+v s)+(γ*θ)*(s : ℝ)
    ring
  unfold ouInput
  rw [he]
  change a+lift H.coe_nonneg 1 (_+(γ*θ) • timePath H) t=_
  rw [lift_add_time]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

end
end MindFormal.A695LearningValue
