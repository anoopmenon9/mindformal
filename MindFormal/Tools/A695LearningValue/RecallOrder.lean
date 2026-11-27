import MindFormal.Tools.A695LearningValue.RecallForcing
import MindFormal.Tools.A695LearningValue.ReflectionOrder

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set ReflectedOU
open scoped NNReal

theorem recall_path_order (H : ℝ≥0) (a γ : ℝ) {K L : ℝ} (hKL : K ≤ L)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (t : HorizonTime (H : ℝ)) :
    centeredOU H a γ (K • recallForcing (H : ℝ)) w t ≤
      centeredOU H a γ (L • recallForcing (H : ℝ)) w t := by
  let f := ouInput H a γ (K • recallForcing (H : ℝ)) (centerPath H w)
  let g := ouInput H a γ (L • recallForcing (H : ℝ)) (centerPath H w)
  let h : HorizonTime (H : ℝ) → ℝ :=
    fun s ↦ ((L-K)/4)*(Real.exp (s : ℝ)-1-(s : ℝ))
  have hc : 0 ≤ (L-K)/4 := by linarith
  have hm : Monotone h := fun s r hsr ↦ mul_le_mul_of_nonneg_left
    (recall_direction_strictMono.monotoneOn s.property.1 r.property.1 hsr) hc
  have hn (s : HorizonTime (H : ℝ)) : 0 ≤ h s := by
    have hh := recall_direction_strictMono.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0)
      s.property.1 s.property.1
    apply mul_nonneg hc
    simpa only [Real.exp_zero,sub_self,sub_zero] using hh
  have he (s : HorizonTime (H : ℝ)) : g s=f s+h s := by
    have hq (c : ℝ) : c • recallForcing (H : ℝ)=0+c • recallForcing (H : ℝ) :=
      (zero_add _).symm
    dsimp only [f,g]
    rw [hq K,hq L,ouInput_recall_shift,ouInput_recall_shift]
    dsimp only [h]
    ring
  exact mul_le_mul_of_nonneg_left (reflection_nondecreasing_shift f g h hm hn he t)
    (Real.exp_pos (-1*(t : ℝ))).le

theorem recall_maximum_order (H : ℝ≥0) (a γ : ℝ) {K L : ℝ} (hKL : K ≤ L)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ)) w) ≤
      pathMaximum (centeredOU H a γ (L • recallForcing (H : ℝ)) w) :=
  pathMaximum_mono H.coe_nonneg _ _ (recall_path_order H a γ hKL w)

end
end MindFormal.A695LearningValue
