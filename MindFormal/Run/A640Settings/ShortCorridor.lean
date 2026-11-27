import MindFormal.Run.A640Settings.ModeReference
import MindFormal.Equations.BoxCoefficients
import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def referenceBox {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : ℝ := ‖R.path‖+1

def referenceConstant {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (hd : PhysicalCoefficientRegularity d) (U : ℝ) : ℝ≥0 :=
  fullBoxLipschitz d hd U (referenceBox R)

def referencePrice {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (hd : PhysicalCoefficientRegularity d) (U b : ℝ) : ℝ :=
  2*b*Real.exp (2*referenceConstant R hd U*(H:ℝ))

/-- The complete native solution is close to its verified zero-driver reference
when the two actual read histories give the same forcing modes through the
tested horizon. The local coefficient bound is derived from physical regularity
on a compact ball. Reflection, both learning writers, the vector value bank and
all traces are included. The only stochastic input is the original additive
driver's bound; a full-state enclosure is an output. -/
theorem native_reference_corridor (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (R : LearningReference G.data H) (U b : ℝ) (hb : 0≤b)
    (hstart : R.start=G.start)
    (hu : ∀ t∈Icc (0:ℝ) H,‖R.input t‖≤U)
    (hi : EqOn G.input R.input (Ioc 0 (H:ℝ)))
    (hq : EqOn G.pulse R.mode (Ioc 0 (H:ℝ)))
    (hw : ∀ t : HorizonTime (H:ℝ),‖G.driver ⟨t,t.property.1⟩‖≤b)
    (hclose : referencePrice R G.regular U b<1) :
    ∀ t∈Icc (0:ℝ) H,
      ‖G.state t-R.path.IccExtend H.coe_nonneg t‖≤referencePrice R G.regular U b := by
  let D := G.toFinite H
  let x := D.response D.coupledHistory
  let F := learningForcing G.data H.coe_nonneg R.input R.mode x
  obtain ⟨hx0,hxp,hf,hxe⟩ := physical_response_spec D D.coupledHistory
  have he : EqOn
      (fun s ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
        (historyPulse (D.pause true) (D.coupledHistory true).val s)
        (x.IccExtend H.coe_nonneg s)) F (Ioc 0 (H:ℝ)) := by
    intro s hs
    have his := (physicalGlobal_input_eq G H s ⟨hs.1.le,hs.2⟩).symm.trans (hi hs)
    have hqs := (funext (physicalGlobal_pulse_eq G H s ⟨hs.1.le,hs.2⟩)).symm.trans (hq hs)
    change historyPulse (D.pause true) (D.coupledHistory true).val s=R.mode s at hqs
    change assembledDrift G.data _ _ _=assembledDrift G.data _ _ _
    rw [his,hqs]
  have hF : IntervalIntegrable F volume 0 H := hf.congr_uIoo (by
    intro s hs
    rw [uIoo_of_le H.coe_nonneg] at hs
    exact he ⟨hs.1,hs.2.le⟩)
  have hx : reflectedForcing H.coe_nonneg mindFloor F hF G.start.val D.driver=x :=
    (reflected_forcing_congr_Ioc H.coe_nonneg mindFloor _ _ hf hF G.start.val D.driver he).symm.trans hxe
  have hR0 : R.path ⟨0,le_rfl,H.coe_nonneg⟩=R.start.val := by
    have h0 := congrArg (fun p : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ) ↦
      p ⟨0,le_rfl,H.coe_nonneg⟩) (learningReference_floor_inactive R)
    simpa [LearningReference.free,forcingInput,horizonPrimitive] using h0
  have hU : 0≤U := (norm_nonneg _).trans (hu 0 ⟨le_rfl,H.coe_nonneg⟩)
  have hbox : 0≤referenceBox R := by unfold referenceBox; positivity
  have hlocal (s : HorizonTime (H:ℝ)) (hs : ‖x s-R.path s‖≤1) :
      ‖F s-learningForcing G.data H.coe_nonneg R.input R.mode R.path s‖≤
        referenceConstant R G.regular U*‖x s-R.path s‖+0 := by
    have hxB : ‖x s‖≤referenceBox R := by
      have hn := norm_le_norm_sub_add (x s) (R.path s)
      unfold referenceBox
      linarith [R.path.norm_coe_le_norm s]
    have hyB : ‖R.path s‖≤referenceBox R := by
      unfold referenceBox
      linarith [R.path.norm_coe_le_norm s]
    have hqb : ‖R.mode s‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
      intro i
      rcases R.mode_binary s s.property i with h | h <;> simp_all
    have hh := physicalDrift_box_difference G.data G.regular hU hbox
      (R.input s) (R.mode s) (R.input s) (R.mode s) (x s) (R.path s)
      (hu s s.property) hqb hxB (hu s s.property) hqb hyB
      (R.input_nonnegative s s.property) (R.input_nonnegative s s.property)
      (R.mode_binary s s.property) (R.mode_binary s s.property) (hxp s).2 (R.physical s).2
    simpa only [F,learningForcing,ContinuousMap.coe_IccExtend,Set.IccExtend_val,sub_self,norm_zero,zero_add,add_zero,
      referenceConstant] using hh
  have hc := reflectedForcing_corridor_closed H.coe_nonneg mindFloor F
    (learningForcing G.data H.coe_nonneg R.input R.mode R.path) hF R.integrable
    G.start.val R.start.val D.driver 0 x R.path hx R.equation
    (d0:=0) (dw:=b) (L:=referenceConstant R G.regular U) (Δ:=0) (R:=1)
    le_rfl hb (referenceConstant R G.regular U).coe_nonneg le_rfl
    (by rw [hstart,sub_self,norm_zero])
    (fun _ _ s _ ↦ by
      change ‖G.driver ⟨s,s.property.1⟩-0‖≤b
      simpa only [sub_zero] using hw s)
    (fun _ ↦ 0) (intervalIntegrable_const) (fun _ ↦ by simp) hlocal
    (by rw [hx0,hR0,hstart];change ‖G.start.val-G.start.val‖<1;norm_num)
    (by simpa only [zero_add,add_zero,referencePrice] using hclose)
  intro t ht
  rw [physicalGlobal_state_eq G H t ht]
  simp only [ContinuousMap.coe_IccExtend,IccExtend_of_mem H.coe_nonneg _ ht]
  change ‖x ⟨t,ht⟩-R.path ⟨t,ht⟩‖≤2*b*Real.exp (2*referenceConstant R G.regular U*(H:ℝ))
  simpa only [zero_add,add_zero] using (hc ⟨t,ht⟩).1

end
end MindFormal.A640Settings
