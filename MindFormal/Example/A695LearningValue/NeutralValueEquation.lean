import MindFormal.Example.A695LearningValue.NeutralGlobal
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def creditRate (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  capSlope (r eps winner a i t)*(x eps winner a i t-r eps winner a i t)

def residual (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) : ℝ :=
  1+∑ i,(creditRate eps winner a i t-cap (r eps winner a i t))*v eps winner a i t

def vd (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) : ℝ :=
  (1/10000)*cap (r eps winner a i t)*residual eps winner a t

def V (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ v eps winner a i t

def VD (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ vd eps winner a i t

theorem r_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    Continuous (r eps winner a i) := by
  unfold r mindTrace
  exact (continuous_apply (.inr (.inr (.inr (i,()))))).comp
    (R eps winner a).state.continuous

theorem x_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    Continuous (x eps winner a i) := by
  unfold x mindActivity
  exact (continuous_apply (.inr (.inl i))).comp (R eps winner a).state.continuous

theorem v_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    Continuous (v eps winner a i) := by
  unfold v mindValue
  exact (continuous_apply (.inr (.inr (.inl (i,0,()))))).comp
    (R eps winner a).state.continuous

theorem creditRate_original (eps : ℝ) (winner : Fin 2) (a : ℝ≥0)
    (i : Fin 2) (t : ℝ) :
    assembledPresenceRate (R eps winner a).data ((R eps winner a).state t) i =
      creditRate eps winner a i t := by
  have hd : (R eps winner a).data.presenceDerivative =
      canonicalPresenceGradient presence := rfl
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,hd,data_rate]
  unfold canonicalPresenceGradient
  have hr : 0 ≤ mindTrace ((R eps winner a).state t) i := by
    change 0 ≤ mindTrace ((R eps winner a).realPath t).val i
    exact ((R eps winner a).realPath t).property.2 i
  rw [presence_fderiv _ hr]
  simp [creditRate,r,x]

theorem residual_original (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (t : ℝ) :
    assembledResidual (R eps winner a).data ((R eps winner a).input t)
      ((R eps winner a).state t) () 0 = residual eps winner a t := by
  have hp : (R eps winner a).data.presence = presence := rfl
  have htau : (R eps winner a).data.τ () = 1 := by
    norm_num [R,nativeReference,mind,data,RationalMind.toInstance,EquationInstance.drift]
  have hrew : (R eps winner a).data.reward ((R eps winner a).input t) 0 = 1 := by
    rw [show (R eps winner a).input t = fun _ ↦ 100 from nativeReference_input _ _ _ _]
    unfold R nativeReference EquationInstance.drift
    dsimp only
    unfold ValueWitnesses.NeutralFocus.mind RationalMind.toInstance
    norm_num [ValueWitnesses.NeutralFocus.data]
  simp only [assembledResidual,hrew,creditRate_original,hp,htau,div_one,
    presence,residual,r,v]

theorem vd_original (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) (t : ℝ) :
    assembledDrift (R eps winner a).data ((R eps winner a).input t)
      ((R eps winner a).pulse t) ((R eps winner a).state t) (.inr (.inr (.inl (i,0,())))) =
        vd eps winner a i t := by
  have hp : (R eps winner a).data.presence = presence := rfl
  have heta : (R eps winner a).data.η 0 = 1/10000 := by
    norm_num [R,nativeReference,mind,data,RationalMind.toInstance,EquationInstance.drift]
  have hk (z : Fin 1 → ℝ) : (R eps winner a).data.response z 0 = z 0 := by
    norm_num [R,nativeReference,mind,data,RationalMind.toInstance,EquationInstance.drift]
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hp,heta,hk,residual_original]
  dsimp [vd,presence,r]
  ring

theorem residual_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) :
    Continuous (residual eps winner a) := by
  unfold residual creditRate
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  exact (((cap_slope_lipschitz.continuous.comp (r_continuous eps winner a i)).mul
    ((x_continuous eps winner a i).sub (r_continuous eps winner a i))).sub
    ((continuous_iff_continuousAt.mpr (fun z ↦ (cap_deriv z).continuousAt)).comp
      (r_continuous eps winner a i))).mul (v_continuous eps winner a i)

theorem vd_continuous (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2) :
    Continuous (vd eps winner a i) := by
  unfold vd
  exact (continuous_const.mul
    ((continuous_iff_continuousAt.mpr (fun z ↦ (cap_deriv z).continuousAt)).comp
      (r_continuous eps winner a i))).mul (residual_continuous eps winner a)

theorem v_increment (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) (i : Fin 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    v eps winner a i t-v eps winner a i s = ∫ z in s..t,vd eps winner a i z := by
  have hh := physicalGlobal_increment (R eps winner a)
    (.inr (.inr (.inl (i,0,())))) rfl hs hst
  simpa only [vd_original,show (R eps winner a).driver=0 from rfl,
    ContinuousMap.zero_apply,Pi.zero_apply,sub_self,add_zero,v,mindValue] using hh

theorem V_integral (eps : ℝ) (winner : Fin 2) (a : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    V eps winner a t = ∫ s in (0:ℝ)..t,VD eps winner a s := by
  ext i
  have hh := v_increment eps winner a i le_rfl ht
  rw [initial_v,sub_zero] at hh
  have hi : IntervalIntegrable (VD eps winner a) volume 0 t := by
    exact (continuous_pi (fun i ↦ vd_continuous eps winner a i)).intervalIntegrable _ _
  have he := (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)
    |>.intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..t,VD eps winner a s i) = (∫ s in (0:ℝ)..t,VD eps winner a s) i at he
  rw [← he]
  exact hh

end
end MindFormal.A695LearningValue.Neutral
