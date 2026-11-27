import MindFormal.Tools.A695LearningValue.OUContinuity
import MindFormal.Tools.A695LearningValue.ReflectionOrder

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set ReflectedOU
open scoped NNReal

theorem centeredOU_initial_order (H : ℝ≥0) {a b : ℝ} (hab : a ≤ b) (γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (t : HorizonTime (H : ℝ)) :
    0 ≤ centeredOU H b γ v w t-centeredOU H a γ v w t ∧
    centeredOU H b γ v w t-centeredOU H a γ v w t ≤ Real.exp (-(t : ℝ))*(b-a) := by
  let f := ouInput H a γ v (centerPath H w)
  let g := ouInput H b γ v (centerPath H w)
  have he (s : HorizonTime (H : ℝ)) : g s=f s+(b-a) := by
    dsimp only [f,g,ouInput]
    simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
    ring
  have hn (s : HorizonTime (H : ℝ)) : 0 ≤ b-a := sub_nonneg.mpr hab
  have ho := reflection_nondecreasing_shift f g (fun _ ↦ b-a) (fun _ _ _ ↦ le_rfl) hn he t
  have hu := reflection_shift_upper f g (fun _ ↦ b-a) hn he t
  change 0 ≤ Real.exp (-1*t)*floorReflection g t-Real.exp (-1*t)*floorReflection f t ∧
    Real.exp (-1*t)*floorReflection g t-Real.exp (-1*t)*floorReflection f t ≤ _
  simp only [neg_mul,one_mul]
  have hpos := (Real.exp_pos (-(t : ℝ))).le
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ho hpos)
  · have hh := mul_le_mul_of_nonneg_left hu hpos
    nlinarith

/-- Initial-condition discrepancies contract exponentially for the same
entire original path, forcing, and activity loading. -/
theorem centeredOU_initial_contraction (H : ℝ≥0) (a b γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (t : HorizonTime (H : ℝ)) :
    |centeredOU H a γ v w t-centeredOU H b γ v w t| ≤ Real.exp (-(t : ℝ))*|a-b| := by
  rcases le_total a b with hab | hba
  · have hh := centeredOU_initial_order H hab γ v w t
    rw [abs_sub_comm,abs_of_nonneg hh.1,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hh.2
  · have hh := centeredOU_initial_order H hba γ v w t
    rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hh.2

end
end MindFormal.A695LearningValue
