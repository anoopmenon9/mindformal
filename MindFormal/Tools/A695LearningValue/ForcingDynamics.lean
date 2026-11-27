import MindFormal.Tools.A695LearningValue.OUZeroDynamics
import MindFormal.Tools.A695LearningValue.RecallForcing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

/-- Move an explicitly integrated forcing from a continuous primitive
driver into the drift. The same physical regulator proves both equations. -/
theorem scalarDynamics_integrated_forcing {H : ℝ} (hH : 0 ≤ H)
    (x w v : C(HorizonTime H, ℝ)) (f F : ℝ → ℝ)
    (hx : ScalarDynamics hH x (w + v) f) (hF : IntervalIntegrable F volume 0 H)
    (hv : ∀ t : HorizonTime H, v t-v ⟨0,le_rfl,hH⟩=∫ s in (0 : ℝ)..(t : ℝ),F s) :
    ScalarDynamics hH x w (fun s ↦ f s+F s) := by
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  refine ⟨hx.integrable.add hF,⟨k,hk0,hkm,hkf,?_⟩,hx.nonnegative⟩
  intro t
  have hf' : IntervalIntegrable f volume 0 (t : ℝ) := hx.integrable.mono_set (by
    simpa only [uIcc_of_le hH,uIcc_of_le t.property.1] using
      Icc_subset_Icc le_rfl t.property.2)
  have hF' : IntervalIntegrable F volume 0 (t : ℝ) := hF.mono_set (by
    simpa only [uIcc_of_le hH,uIcc_of_le t.property.1] using
      Icc_subset_Icc le_rfl t.property.2)
  rw [intervalIntegral.integral_add hf' hF']
  have hh := hke t
  simp only [ContinuousMap.add_apply] at hh
  have he := hv t
  linarith

theorem recallForcing_integral {H : ℝ} (hH : 0 ≤ H) (t : HorizonTime H) :
    recallForcing H t-recallForcing H ⟨0,le_rfl,hH⟩=
      ∫ s in (0 : ℝ)..(t : ℝ),(1-Real.exp (-s))/4 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r+Real.exp (-r)-1)/4)
      ((1-Real.exp (-s))/4) s := by
    convert ((((hasDerivAt_id s).add ((hasDerivAt_id s).neg.exp)).sub_const 1).div_const 4)
      using 1
    · funext r
      simp only [Pi.add_apply,id_eq,Pi.neg_apply]
    · simp only [id_eq,Pi.neg_apply]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ (1-Real.exp (-s))/4)).intervalIntegrable _ _)]
  rfl

/-- The recall OU map has the advertised time-dependent target and the
original activity driver; the additive forcing is not a held target. -/
theorem centeredOU_recall_dynamics (H : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (γ K : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    ScalarDynamics H.coe_nonneg (centeredOU H a γ (K • recallForcing (H : ℝ)) w)
      (γ • w.comp (realTime H))
      (fun s ↦ K*(1-Real.exp (-s))/4-
        (centeredOU H a γ (K • recallForcing (H : ℝ)) w).IccExtend H.coe_nonneg s) := by
  let v := K • recallForcing (H : ℝ)
  let q := γ • (centerPath H w).comp (realTime H)+v
  let u := ContinuousMap.const _ a+q
  let x := centeredOU H a γ v w
  have hq0 : q ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
    change γ*(w ⟨0,bot_le,bot_le⟩-w ⟨0,bot_le,bot_le⟩)+
      K*recallForcing (H : ℝ) ⟨0,le_rfl,H.coe_nonneg⟩=0
    rw [recallForcing_zero H.coe_nonneg]
    ring
  have hu0 : u ⟨0,le_rfl,H.coe_nonneg⟩=a := by
    change a+q ⟨0,le_rfl,H.coe_nonneg⟩=a
    rw [hq0,add_zero]
  have hpath : decay 1 (floorReflection (lift H.coe_nonneg 1 u))=x := by
    dsimp only [u]
    rw [lift_add,lift_constant]
    rfl
  have hd := initial_reflected_lift_dynamics H.coe_nonneg (1 : ℝ≥0) u (hu0.symm ▸ ha)
  change ScalarDynamics H.coe_nonneg
    (decay 1 (floorReflection (lift H.coe_nonneg 1 u))) u
    (fun s ↦ -(1 : ℝ)*(decay 1 (floorReflection (lift H.coe_nonneg 1 u))).IccExtend
      H.coe_nonneg s) at hd
  rw [hpath] at hd
  have hd' := scalarDynamics_change_driver H.coe_nonneg x u
    (γ • w.comp (realTime H)+v) _ hd (by
      intro t
      change (a+(γ*(w (realTime H t)-w ⟨0,bot_le,bot_le⟩)+v t))-
        (a+(γ*(w (realTime H ⟨0,le_rfl,H.coe_nonneg⟩)-w ⟨0,bot_le,bot_le⟩)+
          v ⟨0,le_rfl,H.coe_nonneg⟩))=
        (γ*w (realTime H t)+v t)-
          (γ*w (realTime H ⟨0,le_rfl,H.coe_nonneg⟩)+v ⟨0,le_rfl,H.coe_nonneg⟩)
      ring)
  have he := scalarDynamics_integrated_forcing H.coe_nonneg x (γ • w.comp (realTime H)) v
    _ (fun s ↦ K*(1-Real.exp (-s))/4) hd'
    ((by fun_prop : Continuous (fun s : ℝ ↦ K*(1-Real.exp (-s))/4)).intervalIntegrable _ _)
    (by
      intro t
      change K*recallForcing (H : ℝ) t-K*recallForcing (H : ℝ)
        ⟨0,le_rfl,H.coe_nonneg⟩=_
      rw [← mul_sub,recallForcing_integral H.coe_nonneg,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring)
  convert he using 1
  funext s
  ring

end
end MindFormal.A695LearningValue
