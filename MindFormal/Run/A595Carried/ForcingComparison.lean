import MindFormal.Run.A595Carried.GlobalComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Perturb complete native coefficients on the same product domain.
The caller proves the forcing bound from both complete states, including
every writer and trace. The native records are not reset. -/
theorem global_forcing_comparison (G R : PhysicalGlobalData N n T Λ)
    (hs : G.state 0 = R.state 0) (hr : R.driver = 0) (H : ℝ≥0)
    {L Δ b : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hb : 0 ≤ b)
    (hfield : ∀ t ∈ Icc (0 : ℝ) H,
      ‖assembledDrift G.data (G.input t) (G.pulse t) (G.state t) -
        assembledDrift R.data (R.input t) (R.pulse t) (R.state t)‖ ≤
          L * ‖G.state t - R.state t‖ + Δ)
    (hn : ∀ t ∈ Icc (0 : ℝ) H, ‖G.driver t.toNNReal‖ ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) H,
      ‖G.state t-R.state t‖ ≤ 2*(b+Δ*H)*Real.exp (2*L*t) := by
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
  have hdr (t : HorizonTime (H : ℝ)) : E.driver t=0 := by
    change R.driver ⟨t,t.property.1⟩=0
    rw [hr]
    rfl
  have hn' (t : HorizonTime (H : ℝ)) : ‖D.driver t-E.driver t‖ ≤ b := by
    rw [hdr,sub_zero]
    have he : (⟨(t : ℝ),t.property.1⟩ : ℝ≥0)=(t : ℝ).toNNReal := by
      ext
      exact (Real.coe_toNNReal _ t.property.1).symm
    change ‖G.driver ⟨t,t.property.1⟩‖ ≤ b
    rw [he]
    exact hn t t.property
  have hfg (t : HorizonTime (H : ℝ)) : ‖f t-g t‖ ≤ L*‖x t-y t‖+Δ := by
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
    exact hfield t t.property
  have hh := reflectedForcing_corridor_prefix H.coe_nonneg mindFloor f g hf hg
    D.start.val E.start.val D.driver E.driver x y hx hy
    (d0 := 0) (dw := b) (Δ := Δ*H) le_rfl hb hL (mul_nonneg hΔ H.coe_nonneg) hstart
    ⟨H,H.coe_nonneg,le_rfl⟩ (fun t _ ↦ hn' t) (fun _ ↦ Δ)
    intervalIntegrable_const (by
      intro t
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using
        mul_le_mul_of_nonneg_left t.property.2 hΔ) (fun t _ ↦ hfg t)
  intro t ht
  simpa only [zero_add,xe,ye] using hh ⟨t,ht⟩ ht.2

end
end MindFormal.A595Carried
