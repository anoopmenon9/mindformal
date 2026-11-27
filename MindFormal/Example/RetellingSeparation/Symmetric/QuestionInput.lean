import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.StableInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def questionInput (sourceQuery high : Bool) (t : ℝ) (i : Contents) : ℝ :=
  (if i=event then 20 else 0)+(if i=primary then (level high+t/100)/10^6 else 0)+
    (if i=questionCue sourceQuery then 10 else 0)

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem action_pause : (ℛ).pause false=100 := by
  change ((100 : ℚ) : ℝ)=100
  norm_num

theorem first_action_release (H : ℝ) (hH : 0 ≤ H) :
    ((ℛ).native H false).release 1=100 := by
  have h := ((ℛ).native H false).next_release 0 0 acknowledgement
    (initial_clocks s hs G hG use sourceQuery high ω H hH).2
  simpa only [zero_add,action_pause] using h

/-- Strict-past feedback sees exactly the acknowledgement through the
first action release. An action at 100 is excluded at time 100 itself. -/
theorem question_past_count (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 100) :
    nextIndex (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val)=1 := by
  let S := (ℛ).native t.toNNReal false
  let h := actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val
  have he0 : (S.search 0).event=some (0,acknowledgement) :=
    (initial_clocks s hs G hG use sourceQuery high ω t.toNNReal t.toNNReal.coe_nonneg).2
  have hslot : (h.val 1).2=Sum.inr () := by
    have hr := (ℰ).support_record_eq t.toNNReal false 1 ω
    change (((ℛ).toFinite t.toNNReal).coupledHistory false).val.val 1 = _ at hr
    change (if ((((ℛ).toFinite t.toNNReal).coupledHistory false).val.val 1).1<t
      then (((ℛ).toFinite t.toNNReal).coupledHistory false).val.val 1
      else emptyActionSlot Contents).2=Sum.inr ()
    rw [hr]
    change (if ((S.search 1).event.elim (emptyActionSlot Contents)
      (fun p ↦ (p.1,Sum.inl p.2))).1<t then
      (S.search 1).event.elim (emptyActionSlot Contents) (fun p ↦ (p.1,Sum.inl p.2))
      else emptyActionSlot Contents).2=Sum.inr ()
    cases he1 : (S.search 1).event with
    | none => simp [emptyActionSlot]
    | some p =>
      have hsep := native_event_separated S (by omega : 0<1) he0 he1
      have hp := action_pause s hs G hG use sourceQuery high ω
      change 0+(ℛ).pause false ≤ p.1 at hsep
      rw [hp] at hsep
      simp only [Option.elim_some]
      rw [ite_eq_right (not_lt.mpr (ht.2.trans (by simpa using hsep)))]
      rfl
  have hle : nextIndex h ≤ 1 := by
    by_contra hh
    exact nextIndex_minimal h (by omega : 1<nextIndex h) hslot
  have hn : nextIndex h ≠ 0 := past_started s hs G hG use sourceQuery high ω t ht.1
  change nextIndex h=1
  omega

theorem actual_inputRead
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω) (t : ℝ) (ht : 0 ≤ t) :
    (ℛ).input t=inputRead use sourceQuery high t
      (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) := by
  unfold PhysicalGlobalData.input
  rw [max_eq_left ht]
  change (if (ℰ).own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem inputRead_question (t : ℝ) (ht : t ∈ Icc delay 100)
    (h : FiniteActionHistory Contents) (hc : nextIndex h = 1) :
    inputRead use sourceQuery high t h=questionInput sourceQuery high t := by
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hout : 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0) :=
    ⟨hD0.le.trans ht.1,ht.2.trans (by norm_num [horizon]),Or.inr (by omega)⟩
  have hpos : 0 < questionLength := by unfold questionLength; positivity [epsilon_pos]
  have hq : delay ≤ t ∧ t<100+questionLength ∧ nextIndex h=1 :=
    ⟨ht.1,by linarith [ht.2],hc⟩
  have h1 : ¬ 200-questionLength ≤ t := by
    have hq100 : questionLength < (1 : ℝ) := by norm_num [questionLength,epsilon]
    linarith [ht.2]
  have h2 : ¬ 300-questionLength ≤ t := by
    have hq100 : questionLength < (1 : ℝ) := by norm_num [questionLength,epsilon]
    linarith [ht.2]
  funext i
  simp only [inputRead,hout,not_lt.mpr ht.1,ite_false,hq,h1,h2,
    false_and,add_zero,questionInput]
  simp

theorem actual_question_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    (ℛ).input t=questionInput sourceQuery high t := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ)<99).trans (delay_gt.trans_le ht.1)
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht0.le]
  exact inputRead_question use sourceQuery high t ht _
    (question_past_count s hs G hG use sourceQuery high ω t ⟨ht0,ht.2⟩)

end
end MindFormal.RetellingSeparation.Symmetric
