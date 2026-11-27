import MindFormal.Example.CashDirect.Scores
import MindFormal.Run.CashDirect.DelayedRace
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def targetsAt (changed : Bool) (j : Fin 3) (i : Content) : ℝ :=
  if hi : i.val<2 then target (frame changed j) ⟨i.val,hi⟩ else 0
def needsAt (j : Fin 3) (i : Content) : ℝ :=
  if hi : i.val<2 then needAt j ⟨i.val,hi⟩ else 1

theorem targets_command (changed : Bool) (j : Fin 3) (i : Fin 2) :
    targetsAt changed j (command i) = target (frame changed j) i := by
  simp [targetsAt,command,i.isLt]

theorem needs_command (j : Fin 3) (i : Fin 2) : needsAt j (command i) = needAt j i := by
  simp [needsAt,command,i.isLt]

theorem output_command (i : Fin 2) : mind.reads.outputs (command i)=true := by
  fin_cases i <;> rfl

theorem outputs_iff (i : Content) : mind.reads.outputs i=true ↔ i ∈ Set.range command := by
  constructor
  · intro hi
    have h : i.val<2 := of_decide_eq_true hi
    exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact output_command j

theorem action_bar : mind.reads.actionBar = 3/10 := by
  norm_num [mind,data,RationalMind.toInstance]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω
local notation "S" => PhysicalGlobalData.native R horizon false

theorem native_query (hω : GoodRun G hG changed ω) (j : Fin 3)
    (hr : (S).release j.val ≤ queryStart j)
    (before : ∀ t, (S).release j.val ≤ t → t<queryStart j → ∀ i : Fin 2,
      (R).reads.scores false ((R).realPath t) (command i)<3/10) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
      ((S).search j.val).event = some (t,command (winnerAt changed j)) := by
  have hguard : (fun t i ↦ (R).reads.guards false ((R).realPath t) i) =
      fun t i ↦ if mind.reads.outputs i then
        (R).reads.scores false ((R).realPath t) i-3/10 else -1 := by
    funext t i
    change (if mind.reads.outputs i then
      (R).reads.scores false ((R).realPath t) i-mind.reads.actionBar else -1) = _
    rw [action_bar]
  let srch := ((S).search j.val).reindex hguard rfl rfl
  obtain ⟨t,ht,he⟩ := delayed_first mind.reads.outputs (3/10) 100000000 queryLength
    (1/100000) (queryStart j) ((S).release j.val) horizon
    (targetsAt changed j) (needsAt j) (fun t i ↦ (R).reads.scores false ((R).realPath t) i)
    srch hr (window_horizon j).le (by norm_num) (by norm_num)
    (by
      intro i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [needs_command]
      exact (race_margins changed j).1 k)
    (by
      intro t hrt hta i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      exact before t hrt hta k)
    (by
      intro t ht i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [targets_command,needs_command]
      exact query_score G hG changed ω hω j ht k)
    (command (winnerAt changed j)) (output_command _) (by norm_num [queryLength])
    (by rw [targets_command,needs_command]; exact race_deadline changed j)
    (by
      intro i hne hi _
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [targets_command,needs_command,targets_command,needs_command]
      apply (race_margins changed j).2.2 k
      exact fun hk ↦ hne (congrArg command hk))
  exact ⟨t,ht,by simpa only [srch,NativeSearch.reindex_event] using he⟩

/-- The full clock induction uses the actual hits for both releases. No
state, value bank, focus history or received display is restarted. -/
theorem native_three (hω : GoodRun G hG changed ω) :
    ∀ j : Fin 3, ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength),
      (experiment G hG changed).supportRecord horizon false j.val ω =
        (t,Sum.inl (command (winnerAt changed j))) := by
  have h0 := native_query G hG changed ω hω 0
    (by change (S).release 0 ≤ queryStart 0; rw [(S).initial_release,start_zero])
    (by
      intro t hr ht
      change (S).release 0 ≤ t at hr
      rw [(S).initial_release] at hr
      rw [start_zero] at ht
      linarith)
  obtain ⟨t0,ht0,he0⟩ := h0
  have hpause : (R).pause false=1/100 := by
    change mind.pause false=1/100
    norm_num [mind,data,RationalMind.toInstance]
  have hr1 : (S).release 1 = t0+1/100 := by
    calc
      _ = t0+(R).pause false := (S).next_release 0 t0 _ he0
      _ = _ := by rw [hpause]
  have h1 := native_query G hG changed ω hω 1
    (by
      change (S).release 1 ≤ queryStart 1
      rw [hr1]
      have hg := calendar_gaps
      have hb := ht0.2
      rw [start_zero] at hb
      norm_num [queryLength] at hb
      linarith [hg.1])
    (by
      intro t hr ht i
      apply quiet_score G hG changed ω hω 0 ?_ i
      constructor
      · change queryStart 0+queryLength+1/1000 ≤ t
        change (S).release 1 ≤ t at hr
        rw [hr1] at hr
        have hb := ht0.1
        norm_num [queryLength]
        linarith
      · exact ht.le)
  obtain ⟨t1,ht1,he1⟩ := h1
  have hr2 : (S).release 2 = t1+1/100 := by
    calc
      _ = t1+(R).pause false := (S).next_release 1 t1 _ he1
      _ = _ := by rw [hpause]
  have h2 := native_query G hG changed ω hω 2
    (by
      change (S).release 2 ≤ queryStart 2
      rw [hr2]
      have hg := calendar_gaps
      have hb := ht1.2
      norm_num [queryLength] at hb
      linarith [hg.2.1])
    (by
      intro t hr ht i
      apply quiet_score G hG changed ω hω 1 ?_ i
      constructor
      · change queryStart 1+queryLength+1/1000 ≤ t
        change (S).release 2 ≤ t at hr
        rw [hr2] at hr
        have hb := ht1.1
        norm_num [queryLength]
        linarith
      · exact ht.le)
  obtain ⟨t2,ht2,he2⟩ := h2
  intro j
  fin_cases j
  · exact ⟨t0,ht0,((experiment G hG changed).support_record_event_iff
      horizon false 0 ω t0 _).mpr he0⟩
  · exact ⟨t1,ht1,((experiment G hG changed).support_record_event_iff
      horizon false 1 ω t1 _).mpr he1⟩
  · exact ⟨t2,ht2,((experiment G hG changed).support_record_event_iff
      horizon false 2 ω t2 _).mpr he2⟩

end
end MindFormal.CashDirect
