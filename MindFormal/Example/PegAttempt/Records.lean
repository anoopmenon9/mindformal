import MindFormal.Example.PegAttempt.NativeEvent
import MindFormal.Run.PegAttempt.Replay

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Native chronology identifies the apparatus return on this very run.
There is no illegal placement in the returned arrangement. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
  {ω : Ω} (hω : ω ∈ controlEvent G hG)
local notation "E" => experiment G hG
local notation "R" => StateExperiment.supportHistory (experiment G hG) ω
include hω

theorem input_from_record (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (R).input t = received presentation (1/1000000000000)
      (t,actionPast t (((R).toFinite H).coupledHistory false).val) := by
  rw [physicalGlobal_input_eq R H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω.1]
  rfl

theorem quiet_preparation (t : ℝ) (ht : t ∈ Icc 0 (1/10 : ℝ)) (i : Fin 3) :
    mindActivity ((R).state t) i < 2 := by
  have hh := quiet_activity R i (1/10) (b := 1/1000000000000)
    (by norm_num) (by
      rw [physicalGlobal_state_zero]
      change mindActivity start.val i ≤ 1
      rw [start_activity]
      norm_num) (by
      intro a ha
      have ha' : 0 ≤ a ∧ a ≤ 1/10 := by norm_num at ha; exact ha
      have hd := activity_driver G hG hω i a.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (by norm_num; linarith [ha'.2]))
      rw [Real.coe_toNNReal a ha'.1,max_eq_right (sub_nonpos.mpr ha'.2)] at hd
      simpa using hd) t (by exact_mod_cast ht)
  linarith

omit hω in
theorem focus_guard (t : ℝ) (i : Fin 3) :
    (R).reads.guards true ((R).realPath t) i = mindActivity ((R).state t) i - 2 := by
  change min (mindActivity ((R).state t) i-2)
    (mind.reads.attention (physicalReadState i ((R).realPath t))-2) = _
  rw [attention_read]
  exact min_self _

theorem focus_zero_preparation (t : ℝ) (ht : t ∈ Icc 0 (1/10 : ℝ)) :
    (R).pulse t = 0 := by
  funext i
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  rw [ite_eq_right]
  · rfl
  · rintro ⟨n,s,he,hs,_⟩
    have hh := (((R).native t true).search n).attained s i he
    have hs0 := native_event_time_lower ((R).native t true) n s i he
    have hsp : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) ((R).pause_pos true).le).trans hs0
    rw [focus_guard] at hh
    linarith [quiet_preparation G hG hω s ⟨hsp,hs.trans ht.2⟩ i,hh.2.2]

theorem input_preparation (t : ℝ) (ht : t ∈ Icc 0 (1/10 : ℝ)) :
    (R).input t = fun i ↦ (if i = 0 then 10 else if i = 1 then 10 else 1/10000) +
      if i = 2 then (1/1000000000000)*returnObservation (initial,false) else 0 := by
  rw [input_from_record G hG hω (1/10) t ⟨ht.1,by exact_mod_cast ht.2⟩]
  have hh : historyReturn (actionPast t (((R).toFinite (1/10)).coupledHistory false).val) =
      (initial,false) := by
    apply historyReturn_empty
    have hr := (E).support_record_eq (1/10) false 0 ω
    cases he : (((R).native (↑(1/10 : ℝ≥0)) false).search 0).event with
    | none =>
      rw [he] at hr
      change (((R).toFinite (1/10)).coupledHistory false).val.val 0 =
        emptyActionSlot (Fin 3) at hr
      change (if ((((R).toFinite (1/10)).coupledHistory false).val.val 0).1 < t then
        (((R).toFinite (1/10)).coupledHistory false).val.val 0 else emptyActionSlot (Fin 3)).2 = _
      rw [hr]
      split_ifs <;> rfl
    | some p =>
      have hq := (((R).native (↑(1/10 : ℝ≥0)) false).search 0).attained p.1 p.2 he
      have hp0 : 0 ≤ p.1 := by simpa [NativeSchedule.initial_release] using hq.1
      have hpt : p.1 ≤ 1/10 := by exact_mod_cast hq.2.1
      have hx := quiet_preparation G hG hω p.1 ⟨hp0,hpt⟩ p.2
      have hg := hq.2.2
      change 0 ≤ (if mind.reads.outputs p.2 then
        mind.reads.output (physicalReadState p.2 ((R).realPath p.1))-4 else -1) at hg
      rw [output_read] at hg
      split_ifs at hg
      · change 0 ≤ mindActivity ((R).state p.1) p.2 - 4 at hg
        linarith
      · linarith
  funext i
  simp only [received,observed,hh,presentation]
  by_cases hi : i = 0 <;> by_cases hj : i = 1 <;>
    simp only [hi,hj,ite_true,ite_false,ht.2]

theorem blocked_return_on_event :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 101/1000 ∧
      (E).supportRecord (101/1000) true 0 ω = (s,Sum.inl 1) ∧
      (E).supportRecord (101/1000) false 0 ω = (t,Sum.inl 1) ∧
      0 < mindActivity ((R).state s) 1 ∧
      historyReturn (actionPast (102/1000)
        (((R).toFinite (102/1000)).coupledHistory false).val) = (initial,true) ∧
      (R).input (102/1000) 2 = 1/10000 +
        (1/1000000000000) * returnObservation (initial,true) := by
  obtain ⟨s,t,hs,hst,ht,hf,ha,hxs⟩ := native_on_controlEvent G hG hω
  have he := ((E).support_record_event_iff _ false 0 ω t 1).mp ha
  have hc := native_schedule_horizon_compatible
    (show ((101/1000 : ℝ≥0) : ℝ) ≤ (102/1000 : ℝ≥0) by
      exact_mod_cast (by norm_num : (101/1000 : ℝ) ≤ 102/1000))
    ((R).native (↑(101/1000 : ℝ≥0)) false) ((R).native (↑(102/1000 : ℝ≥0)) false) 0
  have he' : (((R).native (↑(102/1000 : ℝ≥0)) false).search 0).event = some (t,1) :=
    ((censorNativeEvent_some _ _ _).mp (hc.symm.trans he)).1
  have hr := (E).support_record_eq (102/1000) false 0 ω
  rw [he'] at hr
  have hp : (R).pause false = 4 := by
    change (pegPreparationRational.pause false : ℝ) = 4
    norm_num [pegPreparationRational]
  have hnone : (((R).native (↑(102/1000 : ℝ≥0)) false).search 1).event = none := by
    cases hh : (((R).native (↑(102/1000 : ℝ≥0)) false).search 1).event with
    | none => rfl
    | some p =>
      have hl := native_event_time_lower ((R).native (↑(102/1000 : ℝ≥0)) false) 1 p.1 p.2 hh
      have hu := (((R).native (↑(102/1000 : ℝ≥0)) false).search 1).attained p.1 p.2 hh |>.2.1
      rw [hp] at hl
      norm_num at hl
      have hu' : p.1 ≤ 102/1000 := by exact_mod_cast hu
      linarith
  have hr1 := (E).support_record_eq (102/1000) false 1 ω
  rw [hnone] at hr1
  have hreturn := past_after (((R).toFinite (102/1000)).coupledHistory false).val
    (show _ = (t,Sum.inl (1 : Fin 3)) from hr)
    (show _ = emptyActionSlot (Fin 3) from hr1)
    (show t < 102/1000 by linarith)
  refine ⟨s,t,hs,hst,ht,hf,ha,hxs,hreturn,?_⟩
  rw [input_from_record G hG hω (102/1000) (102/1000) (by norm_num)]
  change (1/10000 : ℝ) + (1/1000000000000) * returnObservation
    (historyReturn (actionPast (102/1000)
      (((R).toFinite (102/1000)).coupledHistory false).val)) = _
  rw [hreturn]

end
end MindFormal.PegAttempt
