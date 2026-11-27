import MindFormal.Example.A595Carried.ExactRecallReference
import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def stateError (b : ℝ) : ℝ := 2*b*Real.exp (820*(horizon:ℝ))

theorem error_numeric : stateError allowance<2017/100000000000 := by
  have h := exp_le_expUpper (y:=41/5000) (by norm_num) (by norm_num)
  have he : Real.exp (820*(horizon:ℝ))<(2017/2000:ℝ) := by
    have hr : (expUpper (41/5000):ℝ)<2017/2000 := by
      norm_num [expUpper,Finset.sum_range_succ]
    have h' : Real.exp (820*(horizon:ℝ))≤(expUpper (41/5000):ℝ) := by
      convert h using 1
      norm_num [horizon]
    exact h'.trans_lt hr
  unfold stateError allowance
  nlinarith

theorem error_small {b : ℝ} (hb : b≤ allowance) : stateError b<1/1000 := by
  have he := Real.exp_pos (820*(horizon:ℝ))
  have h := mul_le_mul_of_nonneg_right hb he.le
  have hn := error_numeric
  unfold stateError at hn ⊢
  linarith

theorem global_equation (G : PhysicalGlobalData 3 2 Unit Unit) (high : Bool)
    (hd : G.data=(Active.mind 1 0).drift) (hi : G.state 0=(initial high).val)
    (hu : EqOn G.input (fun _ ↦ after) (Ioo (0:ℝ) horizon))
    (hq : EqOn G.pulse (fun _ ↦ focus) (Ioo (0:ℝ) horizon)) :
    let D := G.toFinite horizon
    PhysicalFixedSolution horizon.coe_nonneg (Active.mind 1 0).drift
      (fun _ ↦ after) (fun _ ↦ focus) (initial high).val D.driver
      (D.response D.coupledHistory) := by
  let D := G.toFinite horizon
  have hs := physical_response_spec D D.coupledHistory
  have hinput : EqOn D.coupledInput (fun _ ↦ after) (Ioo (0:ℝ) horizon) := by
    intro t ht
    exact ((physicalGlobal_input_eq G horizon t ⟨ht.1.le,ht.2.le⟩).symm).trans (hu ht)
  have hpulse : EqOn D.coupledMode (fun _ ↦ focus) (Ioo (0:ℝ) horizon) := by
    intro t ht
    exact (funext (physicalGlobal_pulse_eq G horizon t ⟨ht.1.le,ht.2.le⟩)).symm.trans (hq ht)
  have he := physicalSolution_data_open_transfer horizon.coe_nonneg D.data _ _
    (fun _ ↦ after) (fun _ ↦ focus) hinput hpulse D.start.val D.driver
    (D.response D.coupledHistory) hs
  have hs0 : D.start.val=(initial high).val := (physicalGlobal_state_zero G).symm.trans hi
  change PhysicalFixedSolution horizon.coe_nonneg G.data _ _ D.start.val _ _ at he
  rw [hd,hs0] at he
  exact he

/-- The actual native solution is compared with the complete reference,
including the minimal zero-floor reflection and every original driver. -/
theorem global_corridor (G : PhysicalGlobalData 3 2 Unit Unit) (high : Bool)
    (hd : G.data=(Active.mind 1 0).drift) (hi : G.state 0=(initial high).val)
    (hu : EqOn G.input (fun _ ↦ after) (Ioo (0:ℝ) horizon))
    (hq : EqOn G.pulse (fun _ ↦ focus) (Ioo (0:ℝ) horizon))
    {b : ℝ} (hb : 0≤ b) (hble : b≤ allowance)
    (hw : ∀ t : HorizonTime (horizon:ℝ),‖(G.toFinite horizon).driver t‖≤ b) :
    ∀ t : HorizonTime (horizon:ℝ),
      ‖G.state t-(reference high).path t‖≤ stateError b := by
  let D := G.toFinite horizon
  let x := D.response D.coupledHistory
  have hx := global_equation G high hd hi hu hq
  obtain ⟨hx0,hphys,hf,hfix⟩ := hx
  let f := fun t ↦ assembledDrift (Active.mind 1 0).drift after focus
    (x.IccExtend horizon.coe_nonneg t)
  let g := learningForcing (Active.mind 1 0).drift horizon.coe_nonneg
    (reference high).input (reference high).mode (reference high).path
  have hlocal (t : HorizonTime (horizon:ℝ))
      (ht : ‖x t-(reference high).path t‖≤1/1000) :
      ‖f t-g t‖≤410*‖x t-(reference high).path t‖+0 := by
    have he : referencePath high t=(reference high).path t :=
      Set.IccExtend_val horizon.coe_nonneg (reference high).path t
    have hxmem : x t∈Active.box := by
      apply initial_ball_box high _ (hphys t)
      have htr := norm_sub_le_norm_sub_add_norm_sub (x t) ((reference high).path t) (initial high).val
      have hr := reference_enclosure high t.property
      rw [he] at hr
      linarith
    have heX : x.IccExtend horizon.coe_nonneg t=x t :=
      Set.IccExtend_val horizon.coe_nonneg x t
    change ‖assembledDrift (Active.mind 1 0).drift after focus (x.IccExtend horizon.coe_nonneg t)-
      assembledDrift (Active.mind 1 0).drift after focus (referencePath high t)‖≤_
    rw [heX,he,Active.field_eq 1 0 _ (hphys t),Active.field_eq 1 0 _ ((reference high).physical t)]
    simpa only [add_zero] using Active.field_lipschitz _ hxmem _
      (by rw [←he]; exact reference_box high t.property)
  have hz : ‖x ⟨0,le_rfl,horizon.coe_nonneg⟩-
      (reference high).path ⟨0,le_rfl,horizon.coe_nonneg⟩‖<1/1000 := by
    rw [hx0,learningReference_initial]
    change ‖(initial high).val-(initial high).val‖<1/1000
    norm_num
  have hc := reflectedForcing_corridor_closed horizon.coe_nonneg mindFloor f g hf
    (reference high).integrable (initial high).val (initial high).val D.driver 0
    x (reference high).path hfix (reference high).equation
    (d0:=0) (dw:=b) (L:=410) (Δ:=0) (R:=1/1000)
    (by norm_num) hb (by norm_num) (by norm_num) (by simp)
    (fun _ _ t _ ↦ by simpa only [ContinuousMap.zero_apply,sub_zero] using hw t)
    (fun _ ↦ 0) intervalIntegrable_const (fun _ ↦ by simp) hlocal hz
    (by simpa only [stateError,zero_add,add_zero,show (2:ℝ)*410=820 by norm_num] using error_small hble)
  intro t
  have hs : x t=G.state t := by
    exact (Set.IccExtend_val horizon.coe_nonneg x t).symm.trans
      (physicalGlobal_state_eq G horizon t t.property).symm
  simpa only [hs,stateError,zero_add,add_zero,show (2:ℝ)*410=820 by norm_num] using (hc t).1

theorem native_reference_eq (high : Bool) {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    (nativeReference high).state t=referencePath high t := by
  have hi : (nativeReference high).state 0=(initial high).val := physicalGlobal_state_zero _
  have hp (c : Bool) : (nativeReference high).pause c=1 := by
    change (mind 1).pause c=1
    norm_num [mind,Source.withOutput,Active.mind,Source.withAttention,Source.withGain,
      Source.withDrive,Active.data,Nonidentification.data,RationalMind.toInstance]
  have hu : EqOn (nativeReference high).input (fun _ ↦ after) (Ioo (0:ℝ) horizon) := by
    intro s hs
    rw [first_return (nativeReference high) horizon 2
      (initial_events _ high hi rfl horizon false) ⟨hs.1,hs.2.le⟩
      (by rw [hp]; exact hs.2.le.trans (by norm_num [horizon]))]
    change returned (firstRecord 2)=after
    simp [returned,firstRecord]
  have hq : EqOn (nativeReference high).pulse (fun _ ↦ focus) (Ioo (0:ℝ) horizon) :=
    fun _ hs ↦ pulse_eq _ high hi rfl (hp true) ⟨hs.1.le,hs.2.le⟩
  have he := global_corridor (nativeReference high) high rfl hi hu hq (b:=0) le_rfl
    (by norm_num [allowance]) (by intro t; change ‖(0:State)‖≤0; simp) ⟨t,ht⟩
  simp only [stateError,mul_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at he
  exact he.trans (Set.IccExtend_val horizon.coe_nonneg (reference high).path ⟨t,ht⟩).symm

end
end MindFormal.A595Carried.ExactRecall
