import MindFormal.Run.A595Carried.ForcingComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A complete reflected comparison removes its first exit from an open
coefficient enclosure. No bound on the unknown native state is a premise. -/
theorem global_closed_comparison (G R : PhysicalGlobalData N n T Λ)
    (hs : G.state 0 = R.state 0) (hr : R.driver = 0) (H : ℝ≥0)
    {L b clearance : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hC : 0 < clearance)
    (hfield : ∀ t ∈ Icc (0 : ℝ) H, ‖G.state t - R.state t‖ ≤ clearance →
      ‖assembledDrift G.data (G.input t) (G.pulse t) (G.state t) -
        assembledDrift R.data (R.input t) (R.pulse t) (R.state t)‖ ≤
          L * ‖G.state t - R.state t‖)
    (hn : ∀ t ∈ Icc (0 : ℝ) H, ‖G.driver t.toNNReal‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * L * H) < clearance) :
    ∀ t ∈ Icc (0 : ℝ) H,
      ‖G.state t-R.state t‖ ≤ 2*b*Real.exp (2*L*H) ∧
        ‖G.state t-R.state t‖ < clearance := by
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
  have xe (t : HorizonTime (H : ℝ)) : x t=G.state t :=
    (Set.IccExtend_val H.coe_nonneg x t).symm.trans
      (physicalGlobal_state_eq G H t t.property).symm
  have ye (t : HorizonTime (H : ℝ)) : y t=R.state t :=
    (Set.IccExtend_val H.coe_nonneg y t).symm.trans
      (physicalGlobal_state_eq R H t t.property).symm
  have hstart : ‖D.start.val-E.start.val‖ ≤ (0 : ℝ) := by
    have he : D.start.val=E.start.val := by
      change G.start.val=R.start.val
      simpa only [physicalGlobal_state_zero] using hs
    rw [he,sub_self,norm_zero]
  have hn' (t : HorizonTime (H : ℝ)) : ‖D.driver t-E.driver t‖ ≤ b := by
    have hdr : E.driver t=0 := by
      change R.driver ⟨t,t.property.1⟩=0
      rw [hr]
      rfl
    rw [hdr,sub_zero]
    have he : (⟨(t : ℝ),t.property.1⟩ : ℝ≥0)=(t : ℝ).toNNReal := by
      ext
      exact (Real.coe_toNNReal _ t.property.1).symm
    change ‖G.driver ⟨t,t.property.1⟩‖ ≤ b
    rw [he]
    exact hn t t.property
  have hfg (t : HorizonTime (H : ℝ)) (ht : ‖x t-y t‖ ≤ clearance) :
      ‖f t-g t‖ ≤ L*‖x t-y t‖+0 := by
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
      inputG,inputR,modeG,modeR,xe,ye,add_zero]
    rw [xe,ye] at ht
    exact hfield t t.property ht
  have hz : ‖x ⟨0,le_rfl,H.coe_nonneg⟩-y ⟨0,le_rfl,H.coe_nonneg⟩‖ < clearance := by
    rw [xe,ye,hs,sub_self,norm_zero]
    exact hC
  have hh := reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf hg
    D.start.val E.start.val D.driver E.driver x y hx hy
    (d0 := 0) (dw := b) (L := L) (Δ := 0) (R := clearance)
    le_rfl hb hL le_rfl hstart (fun _ _ t _ ↦ hn' t)
    (fun _ ↦ 0) intervalIntegrable_const (fun _ ↦ by simp) hfg hz
    (by simpa only [zero_add,add_zero] using hclose)
  intro t ht
  simpa only [zero_add,add_zero,xe,ye] using hh ⟨t,ht⟩

end
end MindFormal.A595Carried
