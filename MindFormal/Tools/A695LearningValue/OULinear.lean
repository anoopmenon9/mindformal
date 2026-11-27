import MindFormal.Tools.A695LearningValue.StartOU
import MindFormal.Tools.A695LearningValue.PassageShiftLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

def timePath (H : ℝ) : C(HorizonTime H, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

theorem lift_add {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (w v : C(HorizonTime H, ℝ)) :
    lift hH ν (w+v)=lift hH ν w+lift hH ν v := by
  ext t
  have hi : (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*(w+v).IccExtend hH s)=
      (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*w.IccExtend hH s)+
      (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*v.IccExtend hH s) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun s : ℝ ↦
        ν*Real.exp (ν*s)*w.IccExtend hH s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ ↦
        ν*Real.exp (ν*s)*v.IccExtend hH s)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [ContinuousMap.IccExtend,Set.IccExtend,ContinuousMap.coe_mk,
      Function.comp_apply,ContinuousMap.add_apply]
    ring
  change Real.exp (ν*t)*(w t+v t)-_=(_-_) + (_-_)
  rw [hi]
  ring

theorem lift_smul {H : ℝ} (hH : 0 ≤ H) (ν c : ℝ)
    (w : C(HorizonTime H, ℝ)) : lift hH ν (c • w)=c • lift hH ν w := by
  ext t
  have hi : (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*(c • w).IccExtend hH s)=
      c*(∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*w.IccExtend hH s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [ContinuousMap.IccExtend,Set.IccExtend,ContinuousMap.coe_mk,
      Function.comp_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  change Real.exp (ν*t)*(c*w t)-_=c*(Real.exp (ν*t)*w t-_)
  rw [hi]
  ring

theorem lift_time {H : ℝ} (hH : 0 ≤ H) (t : HorizonTime H) :
    lift hH 1 (timePath H) t=Real.exp (t : ℝ)-1 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r-1)*Real.exp r) (s*Real.exp s) s := by
    convert ((hasDerivAt_id s).sub_const 1).mul (Real.hasDerivAt_exp s) using 1
    · rfl
    · simp only [id_eq]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ s*Real.exp s)).intervalIntegrable 0 (t : ℝ))
  have hq : (∫ s in (0 : ℝ)..(t : ℝ),1*Real.exp (1*s)*(timePath H).IccExtend hH s)=
      ∫ s in (0 : ℝ)..(t : ℝ),s*Real.exp s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    let r : HorizonTime H := ⟨s,hs.1,hs.2.trans t.2.2⟩
    dsimp only
    rw [show (timePath H).IccExtend hH s=timePath H r from Set.IccExtend_val hH (timePath H) r]
    change 1*Real.exp (1*s)*s=s*Real.exp s
    simp only [one_mul]
    exact mul_comm _ _
  change Real.exp (1*t)*(t : ℝ)-_=Real.exp (t : ℝ)-1
  rw [hq,hi]
  simp only [one_mul,zero_sub,Real.exp_zero,mul_one]
  ring

/-- The integrating-factor transform of a linear deterministic driver
is a strictly increasing positive exponential direction. -/
theorem lift_add_time {H : ℝ} (hH : 0 ≤ H) (w : C(HorizonTime H, ℝ))
    (c : ℝ) (t : HorizonTime H) :
    lift hH 1 (w+c • timePath H) t=lift hH 1 w t+c*(Real.exp (t : ℝ)-1) := by
  rw [lift_add,lift_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,lift_time]

end
end MindFormal.A695LearningValue
