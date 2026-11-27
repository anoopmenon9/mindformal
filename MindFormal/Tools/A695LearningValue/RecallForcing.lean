import MindFormal.Tools.A695LearningValue.OUContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

/-- Accumulated cue forcing; its derivative is `(1-exp(-t))/4`. -/
def recallForcing (H : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ ((t : ℝ)+Real.exp (-(t : ℝ))-1)/4,by fun_prop⟩

theorem recallForcing_zero {H : ℝ} (hH : 0 ≤ H) :
    recallForcing H ⟨0, le_rfl, hH⟩ = 0 := by simp [recallForcing]

theorem recallForcing_lift {H : ℝ} (hH : 0 ≤ H) (t : HorizonTime H) :
    lift hH 1 (recallForcing H) t=(Real.exp (t : ℝ)-1-(t : ℝ))/4 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ ((r-2)*Real.exp r+r)/4)
      (((s-1)*Real.exp s+1)/4) s := by
    convert ((((hasDerivAt_id s).sub_const 2).mul (Real.hasDerivAt_exp s)).add
      (hasDerivAt_id s)).div_const 4 using 1
    · rfl
    · simp only [id_eq]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ ((s-1)*Real.exp s+1)/4)).intervalIntegrable
      0 (t : ℝ))
  have he (s : ℝ) : Real.exp s*Real.exp (-s)=1 := by
    rw [← Real.exp_add]; simp
  have hq : (∫ s in (0 : ℝ)..(t : ℝ),
      1*Real.exp (1*s)*(recallForcing H).IccExtend hH s)=
      ∫ s in (0 : ℝ)..(t : ℝ),((s-1)*Real.exp s+1)/4 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    let r : HorizonTime H := ⟨s,hs.1,hs.2.trans t.2.2⟩
    dsimp only
    rw [show (recallForcing H).IccExtend hH s=recallForcing H r from
      Set.IccExtend_val hH (recallForcing H) r]
    change 1*Real.exp (1*s)*((s+Real.exp (-s)-1)/4)=_
    simp only [one_mul]
    nlinarith only [he s]
  change Real.exp (1*t)*(((t : ℝ)+Real.exp (-(t : ℝ))-1)/4)-_=_
  rw [hq,hi]
  simp only [one_mul,zero_sub,Real.exp_zero,mul_one]
  nlinarith only [he (t : ℝ)]

theorem recall_direction_strictMono :
    StrictMonoOn (fun t : ℝ ↦ Real.exp t-1-t) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
  intro t ht
  rw [interior_Ici] at ht
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s-1-s) (Real.exp t-1) t := by
    convert ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t) using 1
    rfl
  rw [hd.deriv]
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)

theorem recall_direction_positive {t : ℝ} (ht : 0 < t) :
    0 < Real.exp t-1-t := by
  simpa using recall_direction_strictMono (by simp : (0 : ℝ) ∈ Ici 0) ht.le ht

theorem ouInput_recall_shift (H : ℝ≥0) (a γ K : ℝ)
    (v : C(HorizonTime (H : ℝ), ℝ)) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (t : HorizonTime (H : ℝ)) :
    ouInput H a γ (v+K • recallForcing (H : ℝ)) w t=
      ouInput H a γ v w t+K*(Real.exp (t : ℝ)-1-(t : ℝ))/4 := by
  have he : γ • w.comp (realTime H)+(v+K • recallForcing (H : ℝ))=
      (γ • w.comp (realTime H)+v)+K • recallForcing (H : ℝ) := by abel
  unfold ouInput
  rw [he,lift_add,lift_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,
    ContinuousMap.smul_apply,smul_eq_mul,recallForcing_lift]
  ring

/-- Distinct learned coefficients strictly separate a positive-level
passage at which the lower path has just attained that level. -/
theorem ou_maximum_strict_recall (H : ℝ≥0) {a α K L : ℝ}
    (ha : 0 ≤ a) (hα : 0 < α) (haα : a < α) (hKL : K < L)
    (γ : ℝ) (v : C(HorizonTime (H : ℝ), ℝ))
    (hv : v ⟨0, le_rfl, H.coe_nonneg⟩ = 0) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (hmax : pathMaximum (centeredOU H a γ (v + K • recallForcing (H : ℝ)) w) = α) :
    α < pathMaximum (centeredOU H a γ (v+L • recallForcing (H : ℝ)) w) := by
  let f := ouInput H a γ (v+K • recallForcing (H : ℝ)) (centerPath H w)
  let g := ouInput H a γ (v+L • recallForcing (H : ℝ)) (centerPath H w)
  let d : C(HorizonTime (H : ℝ), ℝ) := ⟨fun t ↦ Real.exp (-1*t),by fun_prop⟩
  let h : HorizonTime (H : ℝ) → ℝ :=
    fun t ↦ ((L-K)/4)*(Real.exp (t : ℝ)-1-(t : ℝ))
  have hc : 0 < (L-K)/4 := by linarith
  have hinc : StrictMono h := by
    intro s t hst
    exact mul_lt_mul_of_pos_left (recall_direction_strictMono s.2.1 t.2.1 hst) hc
  have hp (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) : 0 < h t :=
    mul_pos hc (recall_direction_positive ht)
  have heq (t : HorizonTime (H : ℝ)) : g t=f t+h t := by
    dsimp only [g,f]
    rw [ouInput_recall_shift,ouInput_recall_shift]
    dsimp only [h]
    ring
  have hstart : (d*floorReflection f) ⟨0,le_rfl,H.coe_nonneg⟩ < α := by
    change centeredOU H a γ (v+K • recallForcing (H : ℝ)) w
      ⟨0,le_rfl,H.coe_nonneg⟩ < α
    rw [centeredOU_initial H ha γ _ (by
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
        recallForcing_zero H.coe_nonneg,hv,mul_zero,add_zero])]
    exact haα
  exact pathMaximum_strict_shift H.coe_nonneg f g d (fun _ ↦ Real.exp_pos _)
    h hinc hp heq hα hstart hmax

end
end MindFormal.A695LearningValue
