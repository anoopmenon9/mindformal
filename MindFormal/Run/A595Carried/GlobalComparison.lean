import MindFormal.Run.FullReferenceEvent
import MindFormal.Run.CoupledFrozenCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Compare two complete native global solutions after their own inputs and
pulses have been identified. Both paths already have independently proved
enclosures, so this estimate needs no artificial small-error condition. -/
theorem global_comparison (G R : PhysicalGlobalData N n T Λ)
    (hd : R.data=G.data) (hs : G.state 0=R.state 0) (hr : R.driver=0)
    (H : ℝ≥0) {U S b : ℝ} (hU : 0≤ U) (hS : 0≤ S) (hb : 0≤ b)
    (hu : ∀ t∈Icc (0:ℝ) H,0≤ G.input t ∧ ‖G.input t‖≤ U)
    (hq : ∀ t∈Icc (0:ℝ) H,∀ i,G.pulse t i∈({0,1}:Set ℝ))
    (hi : ∀ t∈Icc (0:ℝ) H,G.input t=R.input t)
    (hp : ∀ t∈Icc (0:ℝ) H,G.pulse t=R.pulse t)
    (hbox : ∀ t∈Icc (0:ℝ) H,‖G.state t‖≤ S ∧ ‖R.state t‖≤ S)
    (hn : ∀ t∈Icc (0:ℝ) H,‖G.driver t.toNNReal‖≤ b) :
    ∀ t∈Icc (0:ℝ) H,‖G.state t-R.state t‖≤
      2*b*Real.exp (2*(fullBoxLipschitz G.data G.regular U S:ℝ)*t) := by
  let D := G.toFinite H
  let E := R.toFinite H
  let x := D.response D.coupledHistory
  let y := E.response E.coupledHistory
  let f := fun s ↦ assembledDrift D.data (D.coupledInput s) (D.coupledMode s)
    (x.IccExtend H.coe_nonneg s)
  let g := fun s ↦ assembledDrift E.data (E.coupledInput s) (E.coupledMode s)
    (y.IccExtend H.coe_nonneg s)
  obtain ⟨_,_,hf,hx⟩ := physical_response_spec D D.coupledHistory
  obtain ⟨_,_,hg,hy⟩ := physical_response_spec E E.coupledHistory
  have xe (t : HorizonTime (H:ℝ)) : x t=G.state t := by
    exact (Set.IccExtend_val H.coe_nonneg x t).symm.trans
      (physicalGlobal_state_eq G H t t.property).symm
  have ye (t : HorizonTime (H:ℝ)) : y t=R.state t := by
    exact (Set.IccExtend_val H.coe_nonneg y t).symm.trans
      (physicalGlobal_state_eq R H t t.property).symm
  have hstart : ‖D.start.val-E.start.val‖≤ (0:ℝ) := by
    have he : D.start.val=E.start.val := by
      change G.start.val=R.start.val
      simpa only [physicalGlobal_state_zero] using hs
    rw [he,sub_self,norm_zero]
  have hdr (t : HorizonTime (H:ℝ)) : E.driver t=0 := by
    change R.driver ⟨t,t.property.1⟩=0
    rw [hr]
    rfl
  have hn' (t : HorizonTime (H:ℝ)) : ‖D.driver t-E.driver t‖≤ b := by
    rw [hdr,sub_zero]
    have he : (⟨(t:ℝ),t.property.1⟩:ℝ≥0)=(t:ℝ).toNNReal := by
      ext
      exact (Real.coe_toNNReal _ t.property.1).symm
    change ‖G.driver ⟨t,t.property.1⟩‖≤ b
    rw [he]
    exact hn t t.property
  have localbound (t : HorizonTime (H:ℝ)) :
      ‖f t-g t‖≤ (fullBoxLipschitz G.data G.regular U S:ℝ)*‖x t-y t‖+0 := by
    have inputG : D.coupledInput t=G.input t :=
      (physicalGlobal_input_eq G H t t.property).symm
    have inputR : E.coupledInput t=R.input t :=
      (physicalGlobal_input_eq R H t t.property).symm
    have modeG : D.coupledMode t=G.pulse t :=
      (funext (physicalGlobal_pulse_eq G H t t.property)).symm
    have modeR : E.coupledMode t=R.pulse t :=
      (funext (physicalGlobal_pulse_eq R H t t.property)).symm
    dsimp only [f,g]
    rw [show x.IccExtend H.coe_nonneg t=x t from Set.IccExtend_val H.coe_nonneg x t,
      show y.IccExtend H.coe_nonneg t=y t from Set.IccExtend_val H.coe_nonneg y t,
      inputG,inputR,modeG,modeR,xe,ye]
    change ‖assembledDrift G.data _ _ _-assembledDrift R.data _ _ _‖≤ _
    rw [hd,← hi t t.property,← hp t t.property]
    have hqnorm := binary_array_norm _ (hq t t.property)
    have hh := physicalDrift_box_difference G.data G.regular hU hS
      (G.input t) (G.pulse t) (G.input t) (G.pulse t) (G.state t) (R.state t)
      (hu t t.property).2 hqnorm (hbox t t.property).1
      (hu t t.property).2 hqnorm (hbox t t.property).2
      (hu t t.property).1 (hu t t.property).1 (hq t t.property) (hq t t.property)
      (G.realPath t).property.2 (R.realPath t).property.2
    simpa only [sub_self,norm_zero,zero_add,add_zero,xe,ye] using hh
  have h := reflectedForcing_corridor_prefix H.coe_nonneg mindFloor f g hf hg
    D.start.val E.start.val D.driver E.driver x y hx hy
    (d0:=0) (dw:=b) (Δ:=0) le_rfl hb
    (fullBoxLipschitz G.data G.regular U S).coe_nonneg le_rfl hstart
    ⟨H,H.coe_nonneg,le_rfl⟩ (fun s _ ↦ hn' s) (fun _ ↦ 0)
    intervalIntegrable_const (by simp) (fun s _ ↦ localbound s)
  intro t ht
  simpa only [zero_add,add_zero,xe,ye] using h ⟨t,ht⟩ ht.2

end
end MindFormal.A595Carried
