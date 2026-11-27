import MindFormal.Example.CashDirect.Price

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem final_pause_covers_horizon : (horizon:ℝ) < queryStart 2+1/100 := by
  have hl := Real.le_log_one_add_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1000/7119)
  norm_num at hl
  norm_num [queryStart,queryMoney,amountTime,meanAmount,localRead,
    baseline,scale,amountRead,queryAmount,horizon]
  linarith

theorem attention_read (z : PhysicalState 4 2 Unit Unit) (i : Content) :
    mind.reads.scores true z i = mindActivity z.val i := by
  simp [mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply,
    PhysicalNativeReads.scores,physicalReadState,mindActivity]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω
local notation "S" => PhysicalGlobalData.native R horizon false

/-- Every recorded answer is aware and attention-qualified in the same state.
Native earliest/maximal/priority rules, rather than a supplied response map,
determine its act and every competing output. -/
theorem aware_records (hω : GoodRun G hG changed ω) (j : Fin 3) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
      (experiment G hG changed).supportRecord horizon false j.val ω =
        (t,Sum.inl (command (winnerAt changed j))) ∧
      command (winnerAt changed j) ∈ (experiment G hG changed).aware ω t (1/20) ∧
      1/20 ≤ (R).reads.scores true ((R).realPath t) (command (winnerAt changed j)) := by
  obtain ⟨t,ht,he⟩ := native_three G hG changed ω hω j
  have hev := ((experiment G hG changed).support_record_event_iff
    horizon false j.val ω t _).mp he
  have hq := (((S).search j.val).attained t _ hev).2.2
  change 0 ≤ (if mind.reads.outputs (command (winnerAt changed j)) then
    (R).reads.scores false ((R).realPath t) (command (winnerAt changed j))-
      mind.reads.actionBar else -1) at hq
  rw [ite_eq_left (output_command _),action_bar] at hq
  have htH : t ∈ Icc (0:ℝ) horizon :=
    ⟨(start_nonneg j).trans ht.1,ht.2.trans (window_horizon j).le⟩
  have hv0 := value_retention G hG changed ω hω htH (command (winnerAt changed j)) 0
  have hv1 := value_retention G hG changed ω hω htH (command (winnerAt changed j)) 1
  have hr := reference_bound (command (winnerAt changed j)) 0 htH.1
  have hz : referenceValue (command (winnerAt changed j)) 1 t=0 := by
    simp [referenceValue]
  rw [hz,sub_zero] at hv1
  change mind.reads.scores false ((R).realPath t) _-_ ≥ 0 at hq
  rw [output_read] at hq
  change mindActivity ((R).state t) (command (winnerAt changed j))+
    mindValue ((R).state t) (command (winnerAt changed j)) 0 ()-
    mindValue ((R).state t) (command (winnerAt changed j)) 1 ()-3/10 ≥ 0 at hq
  have hx : 1/20 ≤ mindActivity ((R).state t) (command (winnerAt changed j)) := by
    linarith [(abs_le.mp hv0).2,(abs_le.mp hv1).1,(abs_le.mp hr).2]
  exact ⟨t,ht,he,hx,by change 1/20 ≤ mind.reads.scores true _ _; rwa [attention_read]⟩

/-- The finite horizon also contains the strict-past return, and the actual
third act's refractory release is beyond it. -/
theorem no_fourth_act (hω : GoodRun G hG changed ω) :
    (experiment G hG changed).supportRecord horizon false 3 ω=emptyActionSlot Content := by
  obtain ⟨t,ht,he⟩ := native_three G hG changed ω hω 2
  have hev := ((experiment G hG changed).support_record_event_iff
    horizon false 2 ω t _).mp he
  have hp : (R).pause false=1/100 := by
    change mind.pause false=1/100
    norm_num [mind,data,RationalMind.toInstance]
  have hrel : (S).release 3=t+1/100 := by
    calc
      _ = t+(R).pause false := (S).next_release 2 t _ hev
      _ = _ := by rw [hp]
  have hn : ((S).search 3).event=none := by
    cases hh : ((S).search 3).event with
    | none => rfl
    | some p =>
      obtain ⟨hr,hH,_⟩ := ((S).search 3).attained p.1 p.2 hh
      rw [hrel] at hr
      have hlast := final_pause_covers_horizon
      linarith [ht.1]
  rw [(experiment G hG changed).support_record_eq,hn]
  rfl

/-- Identification with the containing finite history holds at every query,
between queries, and after the final answer, including the horizon endpoint. -/
theorem returned_input (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) :
    (R).input t = feedbackInput (presentation changed) horizon small 0 1 2
      (t,actionPast t (((R).toFinite horizon).coupledHistory false).val) := by
  classical
  rw [physicalGlobal_input_eq R horizon t ht]
  change (if (experiment G hG changed).own.data.toPhysicalNoiseData.Good ω then
    feedbackInput (presentation changed) horizon small 0 1 2
      (max t 0,actionPast (max t 0)
        (((R).toFinite horizon).coupledHistory false).val) else 0) = _
  rw [ite_eq_left hω.1,max_eq_left ht.1]

/-- Each actual answer, including the last, belongs to every subsequent
strict-past return through the endpoint. -/
theorem returned_slot (hω : GoodRun G hG changed ω) (j : Fin 3) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
      (experiment G hG changed).supportRecord horizon false j.val ω =
        (t,Sum.inl (command (winnerAt changed j))) ∧
      ∀ s ∈ Ioc t (horizon:ℝ),
        ((actionPast s (((R).toFinite horizon).coupledHistory false).val).val j.val)=
          (t,Sum.inl (command (winnerAt changed j))) := by
  obtain ⟨t,ht,he⟩ := native_three G hG changed ω hω j
  refine ⟨t,ht,he,?_⟩
  intro s hs
  change (((R).toFinite horizon).coupledHistory false).val.val j.val =
    (t,Sum.inl (command (winnerAt changed j))) at he
  simp only [actionPast,he,hs.1,ite_true]

theorem final_return_room (hω : GoodRun G hG changed ω) :
    ∃ t ∈ Icc (queryStart 2) (queryStart 2+queryLength),
      (experiment G hG changed).supportRecord horizon false 2 ω =
        (t,Sum.inl (command (winner changed))) ∧
      t+1/1000 < (horizon:ℝ) := by
  obtain ⟨t,ht,he⟩ := native_three G hG changed ω hω 2
  refine ⟨t,ht,?_,by linarith [complete_horizon,ht.2]⟩
  simpa [winnerAt] using he

end
end MindFormal.CashDirect
