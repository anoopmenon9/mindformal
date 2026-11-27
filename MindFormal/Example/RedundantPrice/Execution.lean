import MindFormal.Example.RedundantPrice.Native
import MindFormal.Tools.RedundantPrice.Offer
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def purchase (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (experiment ε hε expanded G hG).supportRecord 3 false 1 ω=(horizon,Sum.inl 0)}

def executed (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) : Settlement :=
  settle (decide (ω ∈ purchase ε hε expanded G hG))

theorem purchase_measurable (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    MeasurableSet (purchase ε hε expanded G hG) :=
  (experiment ε hε expanded G hG).support_record_measurable 3 false 1
    (measurableSet_singleton _)

/-- The event is the retained native mark; the funded transfer rule is the same in both arms. -/
theorem executed_iff (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    (executed ε hε expanded G hG ω).buyerUnits=1 ↔
      ω ∈ purchase ε hε expanded G hG := by
  simpa only [executed,decide_eq_true_eq] using
    (funded_execution (decide (ω ∈ purchase ε hε expanded G hG))).2.2.2.2.2.2

/-- A closed reporting horizon retains the same native mark on every later horizon. -/
theorem test_record_later (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (w : Fin 13) (he : (experiment ε hε expanded G hG).supportRecord 3 false 1 ω=
      (horizon,Sum.inl w)) (K : ℝ≥0) (hK : horizon ≤ K) :
    (experiment ε hε expanded G hG).supportRecord K false 1 ω=(horizon,Sum.inl w) := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  have he0 := (E.support_record_event_iff 3 false 1 ω horizon w).mp he
  apply (E.support_record_event_iff K false 1 ω horizon w).mpr
  rcases le_total (3:ℝ) K with h3K | hK3
  · have hh := native_schedule_horizon_compatible h3K (R.native 3 false) (R.native K false) 1
    exact ((censorNativeEvent_some 3 _ (horizon,w)).mp (hh.symm.trans he0)).1
  · rw [native_schedule_horizon_compatible hK3 (R.native K false) (R.native 3 false) 1]
    exact (censorNativeEvent_some K _ (horizon,w)).mpr ⟨he0,hK⟩

/-- The next actual lockout excludes all later eligible actions through 2H. -/
theorem post_test_input (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (w : Fin 13) (he : (experiment ε hε expanded G hG).supportRecord 3 false 1 ω=
      (horizon,Sum.inl w)) (t : ℝ) (ht : t ∈ Ioc horizon (2*horizon)) :
    let E := experiment ε hε expanded G hG
    (E.supportHistory ω).input t=presentation expanded (some (decide (w=0))) := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  have ht0 : 0 ≤ t := horizon_pos.le.trans ht.1.le
  let K := t.toNNReal
  let h := ((R.toFinite K).coupledHistory false).val
  have htpos : 0 < t := horizon_pos.trans ht.1
  have he1 := test_record_later ε hε expanded G hG ω w he K
    (ht.1.le.trans (Real.le_coe_toNNReal t))
  have hp0 : (actionPast t h).val 0=(0,Sum.inl 0) := by
    change (if (E.supportRecord K false 0 ω).1<t then E.supportRecord K false 0 ω
      else emptyActionSlot (Fin 13))=_
    rw [first_act]
    simp [htpos]
  have hp1 : (actionPast t h).val 1=(horizon,Sum.inl w) := by
    change (if (E.supportRecord K false 1 ω).1<t then E.supportRecord K false 1 ω
      else emptyActionSlot (Fin 13))=_
    rw [he1]
    simp [ht.1]
  have hp2 : ((actionPast t h).val 2).2=Sum.inr () := by
    change (if (E.supportRecord K false 2 ω).1<t then E.supportRecord K false 2 ω
      else emptyActionSlot (Fin 13)).2=_
    rw [E.support_record_eq]
    cases he2 : ((R.native K false).search 2).event with
    | none => simp [emptyActionSlot]
    | some p =>
      have ha := ((R.native K false).search 2).attained p.1 p.2 he2
      have hr := TaskPreparations.next_release_of_record E ω K 1 horizon w he1
      change (R.native K false).release 2=horizon+horizon at hr
      rw [hr] at ha
      have hnt : ¬p.1<t := by linarith [ha.1,ht.2]
      simp [hnt,emptyActionSlot]
  have hi : nextIndex (actionPast t h)=2 := by
    let : DecidableEq (Fin 13) := fun a b ↦ Classical.propDecidable (a=b)
    have hu := Nat.find_min' (exists_empty _) hp2
    have hlo : 2 ≤ nextIndex (actionPast t h) := by
      by_contra hn
      have heq := Nat.find_spec (exists_empty (actionPast t h))
      change ((actionPast t h).val (nextIndex (actionPast t h))).2=Sum.inr () at heq
      have hj : nextIndex (actionPast t h)=0 ∨ nextIndex (actionPast t h)=1 := by omega
      rcases hj with hj | hj <;> rw [hj] at heq
      · rw [hp0] at heq; contradiction
      · rw [hp1] at heq; contradiction
    exact le_antisymm hu hlo
  have hm : returnMark (actionPast t h)=some (decide (w=0)) := by
    unfold returnMark
    rw [hi]
    norm_num only [show ¬(2:ℕ)≤1 by omega,ite_false,Nat.reduceSub]
    rw [hp1]
    by_cases hw : w=0 <;> simp [hw]
  change R.input t=_
  rw [physicalGlobal_input_eq R K t ⟨ht0,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht0]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation expanded (returnMark (actionPast t h)) else 0)=_
  rw [ite_eq_left hω,hm]

/-- Actual delivered primary packets, on the physical continuation after the trade. -/
theorem material_return (expanded accepted : Bool) :
    (presentation expanded (some accepted) 11,presentation expanded (some accepted) 12)=
      if accepted then (1,1/4) else (1/4,1) := by
  cases accepted <;> norm_num [presentation]

end
end MindFormal.RedundantPrice
