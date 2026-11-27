import MindFormal.Tools.A695LearningValue.OUPassage
import MindFormal.Tools.A695LearningValue.ReflectionOrder

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set ReflectedOU
open scoped NNReal

theorem linearPath_continuous (H : ℝ≥0) : Continuous (linearPath H) := by
  have he (θ : ℝ) : linearPath H θ=θ • linearPath H 1 := by
    ext t
    change θ*(t : ℝ≥0)=θ*(1*(t : ℝ≥0))
    ring
  have hc : Continuous (fun θ : ℝ ↦ θ • linearPath H 1) :=
    continuous_id.smul continuous_const
  exact hc.congr (fun θ ↦ (he θ).symm)

theorem centeredOU_linear_order (H : ℝ≥0) (a : ℝ) {γ θ φ : ℝ}
    (hγ : 0 ≤ γ) (hθφ : θ ≤ φ) (v : C(HorizonTime (H : ℝ), ℝ))
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (t : HorizonTime (H : ℝ)) :
    centeredOU H a γ v (w+linearPath H θ) t ≤
      centeredOU H a γ v (w+linearPath H φ) t := by
  let f := ouInput H a γ v (centerPath H (w+linearPath H θ))
  let g := ouInput H a γ v (centerPath H (w+linearPath H φ))
  let h : HorizonTime (H : ℝ) → ℝ := fun t ↦ γ*(φ-θ)*(Real.exp (t : ℝ)-1)
  have hp : 0 ≤ γ*(φ-θ) := mul_nonneg hγ (sub_nonneg.mpr hθφ)
  have hm : Monotone h := fun s t hst ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr hst) 1) hp
  have hn (s : HorizonTime (H : ℝ)) : 0 ≤ h s :=
    mul_nonneg hp (sub_nonneg.mpr (Real.one_le_exp_iff.mpr s.property.1))
  have he (s : HorizonTime (H : ℝ)) : g s=f s+h s := by
    dsimp only [f,g]
    rw [center_linear,center_linear,ouInput_linear_shift,ouInput_linear_shift]
    dsimp only [h]
    ring
  exact mul_le_mul_of_nonneg_left
    (reflection_nondecreasing_shift f g h hm hn he t) (Real.exp_pos (-1*(t : ℝ))).le

end
end MindFormal.A695LearningValue
