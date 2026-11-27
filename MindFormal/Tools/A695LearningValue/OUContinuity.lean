import MindFormal.Tools.A695LearningValue.OUPassage

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

theorem lift_one_norm {H : ℝ} (hH : 0 ≤ H) (w : C(HorizonTime H, ℝ)) :
    ‖lift hH 1 w‖ ≤ (Real.exp H*(1+H))*‖w‖ := by
  apply (ContinuousMap.norm_le (lift hH 1 w) (by positivity)).mpr
  intro t
  have hi : ‖∫ s in (0 : ℝ)..(t : ℝ),1*Real.exp (1*s)*w.IccExtend hH s‖ ≤
      Real.exp H*‖w‖*(t : ℝ) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (t : ℝ)) (C := Real.exp H*‖w‖)
      (f := fun s ↦ 1*Real.exp (1*s)*w.IccExtend hH s) (by
        intro s hs
        rw [uIoc_of_le t.2.1] at hs
        let r : HorizonTime H := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
        rw [show w.IccExtend hH s=w r from Set.IccExtend_val hH w r]
        simp only [one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (hs.2.trans t.2.2))
          (ContinuousMap.norm_coe_le_norm w r) (abs_nonneg _) (Real.exp_pos _).le)
    simpa only [sub_zero,abs_of_nonneg t.2.1] using hh
  change ‖Real.exp (1*t)*w t-_‖ ≤ _
  calc
    _ ≤ ‖Real.exp (1*t)*w t‖+‖∫ s in (0 : ℝ)..(t : ℝ),
        1*Real.exp (1*s)*w.IccExtend hH s‖ := norm_sub_le _ _
    _ ≤ Real.exp H*‖w‖+Real.exp H*‖w‖*(t : ℝ) := by
      apply add_le_add _ hi
      simp only [one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr t.2.2)
        (ContinuousMap.norm_coe_le_norm w t) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp H*‖w‖+Real.exp H*‖w‖*H := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t.2.2
        (show 0 ≤ Real.exp H*‖w‖ by positivity))
    _ = _ := by ring

def liftOneLinear {H : ℝ} (hH : 0 ≤ H) :
    C(HorizonTime H, ℝ) →ₗ[ℝ] C(HorizonTime H, ℝ) where
  toFun := lift hH 1
  map_add' := lift_add hH 1
  map_smul' := fun c w ↦ lift_smul hH 1 c w

theorem lift_one_continuous {H : ℝ} (hH : 0 ≤ H) : Continuous (lift hH 1) :=
  ((liftOneLinear hH).mkContinuous (Real.exp H*(1+H)) (lift_one_norm hH)).continuous

theorem ouPath_joint_continuous (H : ℝ≥0) (γ : ℝ) :
    Continuous (fun p : ℝ × C(HorizonTime (H : ℝ), ℝ) ×
        C(Icc (0 : ℝ≥0) H, ℝ) ↦ ouPath H p.1 γ p.2.1 p.2.2) := by
  have hw : Continuous (fun p : ℝ × C(HorizonTime (H : ℝ), ℝ) ×
        C(Icc (0 : ℝ≥0) H, ℝ) ↦ γ • p.2.2.comp (realTime H)+p.2.1) :=
    (((ContinuousMap.continuous_precomp _).comp continuous_snd.snd).const_smul γ).add
      continuous_snd.fst
  have hu : Continuous (fun p : ℝ × C(HorizonTime (H : ℝ), ℝ) ×
        C(Icc (0 : ℝ≥0) H, ℝ) ↦ ouInput H p.1 γ p.2.1 p.2.2) :=
    (ContinuousMap.continuous_const'.comp continuous_fst).add
      ((lift_one_continuous H.coe_nonneg).comp hw)
  let d : C(HorizonTime (H : ℝ), ℝ) := ⟨fun t ↦ Real.exp (-1*t),by fun_prop⟩
  change Continuous (fun p : ℝ × C(HorizonTime (H : ℝ), ℝ) ×
    C(Icc (0 : ℝ≥0) H, ℝ) ↦ d*floorReflection (ouInput H p.1 γ p.2.1 p.2.2))
  exact continuous_const.mul ((reflection_continuous (H : ℝ)).comp hu)

theorem centeredOU_joint_continuous (H : ℝ≥0) (γ : ℝ) :
    Continuous (fun p : ℝ × C(HorizonTime (H : ℝ), ℝ) ×
        C(Icc (0 : ℝ≥0) H, ℝ) ↦ centeredOU H p.1 γ p.2.1 p.2.2) :=
  (ouPath_joint_continuous H γ).comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((centerPath_continuous H).comp continuous_snd.snd)))

end
end MindFormal.A695LearningValue
