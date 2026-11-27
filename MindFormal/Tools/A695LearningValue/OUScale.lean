import MindFormal.Tools.A695LearningValue.OUCentered
import MindFormal.Tools.A695LearningValue.PassageAtoms

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set ReflectedOU
open scoped NNReal

theorem floorReflection_scale {H : ℝ} {m : ℝ} (hm : 0 ≤ m)
    (f : C(HorizonTime H, ℝ)) : floorReflection (m • f)=m • floorReflection f := by
  have hmax (x : ℝ) : max (m*x) 0=m*max x 0 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx,max_eq_left (mul_nonneg hm hx)]
    · rw [max_eq_right (not_le.mp hx).le,
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos hm (not_le.mp hx).le),mul_zero]
  have hreg (t : HorizonTime H) : floorRegulator (m • f) t=m*floorRegulator f t := by
    apply le_antisymm
    · obtain ⟨s,hst,hs⟩ := floorRegulator_attained (m • f) t
      rw [hs]
      change max (-(m*f s)) 0 ≤ _
      rw [← mul_neg,hmax]
      exact mul_le_mul_of_nonneg_left (floorRegulator_ge f s t hst) hm
    · obtain ⟨s,hst,hs⟩ := floorRegulator_attained f t
      rw [hs]
      have hh := floorRegulator_ge (m • f) s t hst
      change max (-(m*f s)) 0 ≤ _ at hh
      simpa only [← mul_neg,hmax] using hh
  ext t
  change m*f t+floorRegulator (m • f) t=m*(f t+floorRegulator f t)
  rw [hreg]
  ring

/-- Reflection respects the positive recall scale, including the actual
entering activity, forcing and retained activity noise. -/
theorem centeredOU_scale (H : ℝ≥0) {m : ℝ} (hm : 0 ≤ m) (a γ : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    centeredOU H (m*a) (m*γ) (m • v) w=m • centeredOU H a γ v w := by
  have hd : (m*γ) • (centerPath H w).comp (realTime H)+m • v=
      m • (γ • (centerPath H w).comp (realTime H)+v) := by
    ext t
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  have hi : ouInput H (m*a) (m*γ) (m • v) (centerPath H w)=
      m • ouInput H a γ v (centerPath H w) := by
    unfold ouInput
    rw [hd,lift_smul]
    ext t
    simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,
      ContinuousMap.smul_apply,smul_eq_mul]
    ring
  unfold centeredOU ouPath
  rw [hi,floorReflection_scale hm]
  ext t
  change Real.exp (-1*(t : ℝ))*(m*floorReflection _ t)=
    m*(Real.exp (-1*(t : ℝ))*floorReflection _ t)
  ring

theorem pathMaximum_scale {H : ℝ} (hH : 0 ≤ H) {m : ℝ} (hm : 0 ≤ m)
    (f : C(HorizonTime H, ℝ)) : pathMaximum (m • f)=m*pathMaximum f := by
  obtain ⟨t,ht⟩ := pathMaximum_attained hH f
  apply le_antisymm
  · obtain ⟨s,hs⟩ := pathMaximum_attained hH (m • f)
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (le_pathMaximum f s) hm
  · rw [← ht]
    exact le_pathMaximum (m • f) t

end
end MindFormal.A695LearningValue
