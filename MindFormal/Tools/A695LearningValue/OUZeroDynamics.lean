import MindFormal.Tools.A695LearningValue.OUInitialDynamics
import MindFormal.Tools.A695LearningValue.OUContraction

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

theorem lift_constant {H : ℝ} (hH : 0 ≤ H) (ν c : ℝ) :
    lift hH ν (ContinuousMap.const _ c)=ContinuousMap.const _ c := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ c*Real.exp (ν*r))
      (ν*Real.exp (ν*s)*c) s := by
    convert (((hasDerivAt_id s).const_mul ν).exp).const_mul c using 1
    · rfl
    · simp only [id_eq]; ring
  ext t
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ ν*Real.exp (ν*s)*c)).intervalIntegrable
      0 (t : ℝ))
  change Real.exp (ν*t)*c-
    (∫ s in (0 : ℝ)..(t : ℝ),ν*Real.exp (ν*s)*(ContinuousMap.const _ c).IccExtend hH s)=c
  have hc (s : ℝ) : (ContinuousMap.const (HorizonTime H) c).IccExtend hH s=c := rfl
  simp_rw [hc]
  rw [hi]
  simp only [mul_zero,Real.exp_zero,mul_one]
  ring

/-- Scalar dynamics depend on centered innovations, so adding a constant
to a primitive driver leaves the equation and the physical regulator intact. -/
theorem scalarDynamics_change_driver {H : ℝ} (hH : 0 ≤ H)
    (x w v : C(HorizonTime H, ℝ)) (f : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (he : ∀ t, w t - w ⟨0, le_rfl, hH⟩ = v t - v ⟨0, le_rfl, hH⟩) :
    ScalarDynamics hH x v f := by
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  exact ⟨hx.integrable,⟨k,hk0,hkm,hkf,fun t ↦ by rw [← he t]; exact hke t⟩,
    hx.nonnegative⟩

/-- The centered OU map has its asserted zero-target dynamics for every
nonnegative entering coordinate and every continuous original path. -/
theorem centeredOU_zero_dynamics (H : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    ScalarDynamics H.coe_nonneg (centeredOU H a γ 0 w) (γ • w.comp (realTime H))
      (fun s ↦ 1*(0-(centeredOU H a γ 0 w).IccExtend H.coe_nonneg s)) := by
  let q := γ • (centerPath H w).comp (realTime H)
  let u := ContinuousMap.const _ a+q
  have hq0 : q ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
    change γ*(w ⟨0,bot_le,bot_le⟩-w ⟨0,bot_le,bot_le⟩)=0
    ring
  have hu0 : u ⟨0,le_rfl,H.coe_nonneg⟩=a := by
    change a+q ⟨0,le_rfl,H.coe_nonneg⟩=a
    rw [hq0,add_zero]
  have hpath : decay 1 (floorReflection (lift H.coe_nonneg 1 u))=
      centeredOU H a γ 0 w := by
    dsimp only [u]
    rw [lift_add,lift_constant]
    unfold centeredOU ouPath ouInput
    simp only [add_zero]
    rfl
  have hd := initial_reflected_lift_dynamics H.coe_nonneg (1 : ℝ≥0) u
    (hu0.symm ▸ ha)
  change ScalarDynamics H.coe_nonneg (decay 1 (floorReflection (lift H.coe_nonneg 1 u))) u
    (fun s ↦ -(1 : ℝ)*(decay 1 (floorReflection (lift H.coe_nonneg 1 u))).IccExtend
      H.coe_nonneg s) at hd
  rw [hpath] at hd
  have hd' := scalarDynamics_change_driver H.coe_nonneg _ u (γ • w.comp (realTime H))
    _ hd (by
      intro t
      change (a+γ*(w (realTime H t)-w ⟨0,bot_le,bot_le⟩))-
        (a+γ*(w (realTime H ⟨0,le_rfl,H.coe_nonneg⟩)-w ⟨0,bot_le,bot_le⟩))=
        γ*w (realTime H t)-γ*w (realTime H ⟨0,le_rfl,H.coe_nonneg⟩)
      ring)
  simpa only [one_mul,zero_sub,neg_mul] using hd'

end
end MindFormal.A695LearningValue
