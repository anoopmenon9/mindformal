import MindFormal.Example.A595Carried.ActiveWorld
import MindFormal.Example.A595Carried.ActiveReferenceBounds
import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (ω : ℝ) (z : Ω)

def response : C(HorizonTime (horizon:ℝ),State) :=
  (((experiment B hB ε ω hε).supportHistory z).toFinite horizon).response
    (preActClocks 2)

theorem empty_response_input
    (hz : (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z) (t : ℝ) :
    (((experiment B hB ε ω hε).supportHistory z).toFinite horizon).world.input
      (emptyHistory (Fin 3)) t=before := by
  change (if (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z then
    returned (actionPast (max t 0) (emptyHistory (Fin 3))) else 0)=before
  rw [ite_eq_left hz]
  simp [returned,actionPast,emptyHistory,emptyActionSlot]

theorem response_equation
    (hz : (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z) :
    PhysicalFixedSolution horizon.coe_nonneg (mind 1 0).drift
      (fun _ ↦ before) (fun _ ↦ focus) initial.val
      (((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver
      (response B hB hε ω z) := by
  let D := ((experiment B hB ε ω hε).supportHistory z).toFinite horizon
  have hs := physical_response_spec D (preActClocks 2)
  have hi : EqOn (D.world.input ((preActClocks (2:Fin 3)) false).val)
      (fun _ ↦ before) (Ico 0 (horizon:ℝ)) := by
    intro t _
    exact empty_response_input B hB hε ω z hz t
  have hq : EqOn (historyPulse (D.pause true) ((preActClocks (2:Fin 3)) true).val)
      (fun _ ↦ focus) (Ico 0 (horizon:ℝ)) := by
    intro t ht
    have hp : D.pause true=1 := by
      change (mind ε ω).pause true=1
      norm_num [mind,Source.withDrive,Source.withGain,
        Source.withAttention,data,Nonidentification.data,RationalMind.toInstance]
    change historyPulse (D.pause true) (firstRecord (2:Fin 3)) t=focus
    rw [hp]
    apply firstRecord_focus
    exact ⟨ht.1,ht.2.trans_le (by norm_num [horizon])⟩
  have he := physicalSolution_data_before_transfer horizon.coe_nonneg D.data _ _
    (fun _ ↦ before) (fun _ ↦ focus) hi hq D.start.val D.driver
      (D.response (preActClocks 2)) hs
  change PhysicalFixedSolution horizon.coe_nonneg (mind ε ω).drift
    (fun _ ↦ before) (fun _ ↦ focus) initial.val D.driver (response B hB hε ω z) at he
  rwa [drift_eq] at he

def allowance : ℝ := 1/10000000000
def stateError : ℝ := 2*allowance*Real.exp (820*(horizon:ℝ))
def scoreError : ℝ := 4*stateError

theorem stateError_small : stateError<1/1000000000 := by
  have he := exp_le_expUpper (y:=41/50000) (by norm_num) (by norm_num)
  have he' : Real.exp (820*(horizon:ℝ))≤2 := by
    have hr : (expUpper (41/50000):ℝ)≤2 := by
      norm_num [expUpper,Finset.sum_range_succ]
    have he'' : Real.exp (820*(horizon:ℝ))≤(expUpper (41/50000):ℝ) := by
      convert he using 1
      norm_num [horizon]
    exact he''.trans hr
  unfold stateError allowance
  nlinarith

/-- A complete reflected comparison priced on every original noisy
coordinate. The only localization is proved closed by first contact. -/
theorem response_corridor
    (hz : (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z)
    (hw : ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver t‖≤allowance) :
    ∀ t,‖response B hB hε ω z t-reference.path t‖ ≤ stateError := by
  let x := response B hB hε ω z
  let w := (((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver
  have hx := response_equation B hB hε ω z hz
  obtain ⟨hx0,hphys,hf,hfix⟩ := hx
  let f := fun t ↦ assembledDrift (mind 1 0).drift before focus
    (x.IccExtend horizon.coe_nonneg t)
  let g := learningForcing (mind 1 0).drift horizon.coe_nonneg
    reference.input reference.mode reference.path
  have hlocal (t : HorizonTime (horizon:ℝ))
      (ht : ‖x t-reference.path t‖≤1/1000) :
      ‖f t-g t‖≤410*‖x t-reference.path t‖+0 := by
    have he : referencePath t=reference.path t := by
      exact Set.IccExtend_val horizon.coe_nonneg reference.path t
    have hxmem : x t∈box := by
      apply initial_ball_box
      have htr := norm_sub_le_norm_sub_add_norm_sub (x t) (reference.path t) initial.val
      have hr := reference_enclosure t.property
      rw [he] at hr
      linarith
    have heX : x.IccExtend horizon.coe_nonneg t=x t :=
      Set.IccExtend_val horizon.coe_nonneg x t
    change ‖assembledDrift (mind 1 0).drift before focus
      (x.IccExtend horizon.coe_nonneg t)-assembledDrift (mind 1 0).drift before focus
        (referencePath t)‖≤_
    rw [heX,he,field_eq 1 0 _ (hphys t),field_eq 1 0 _ (reference.physical t)]
    simpa only [add_zero] using field_lipschitz _ hxmem _ (by
      rw [← he]; exact reference_box t.property)
  have hzero : ‖x ⟨0,le_rfl,horizon.coe_nonneg⟩-
      reference.path ⟨0,le_rfl,horizon.coe_nonneg⟩‖<1/1000 := by
    rw [hx0,learningReference_initial]
    change ‖initial.val-initial.val‖<1/1000
    norm_num
  have hc := reflectedForcing_corridor_closed horizon.coe_nonneg mindFloor f g hf
    reference.integrable initial.val initial.val w 0 x reference.path hfix reference.equation
    (d0:=0) (dw:=allowance) (L:=410) (Δ:=0) (R:=1/1000)
    (by norm_num) (by norm_num [allowance]) (by norm_num) (by norm_num)
    (by simp)
    (fun _ _ t _ ↦ by simpa only [ContinuousMap.zero_apply,sub_zero] using hw t)
    (fun _ ↦ 0) intervalIntegrable_const (fun _ ↦ by simp) hlocal hzero
    (by simpa only [stateError,zero_add,add_zero,show (2:ℝ)*410=820 by norm_num] using
          (show stateError<1/1000 from stateError_small.trans (by norm_num)))
  intro t
  simpa only [x,stateError,zero_add,add_zero,show (2:ℝ)*410=820 by norm_num] using (hc t).1

end
end MindFormal.A595Carried.Active
