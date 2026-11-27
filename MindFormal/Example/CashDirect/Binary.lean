import MindFormal.Example.CashDirect.Native
import MindFormal.Run.CashDirect.Binary

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The prospect channel alone certifies a response deadline, independently
of the amount channel's preference gap, including equality at the root. -/
theorem binary_deadline (changed : Bool) (j : Fin 3) :
    needAt j 0+1/100000 ≤
      referenceActivity 100000000 (target (frame changed j) 0) 0 queryLength := by
  have he := exp_three
  cases changed <;> fin_cases j <;>
    norm_num [needAt,readAt,target,frame,referenceActivity,queryLength] <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω
local notation "S" => PhysicalGlobalData.native R horizon false

/-- Every actual query has a binary first act by its deadline without
using race_margins or any strict ordering between the two amount reads. -/
theorem native_binary_query (hω : GoodRun G hG changed ω) (j : Fin 3)
    (hr : (S).release j.val ≤ queryStart j)
    (before : ∀ t, (S).release j.val ≤ t → t<queryStart j → ∀ i : Fin 2,
      (R).reads.scores false ((R).realPath t) (command i)<3/10) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+queryLength), ∃ i : Fin 2,
      ((S).search j.val).event=some (t,command i) := by
  have hguard : (fun t i ↦ (R).reads.guards false ((R).realPath t) i) =
      fun t i ↦ if mind.reads.outputs i then
        (R).reads.scores false ((R).realPath t) i-3/10 else -1 := by
    funext t i
    change (if mind.reads.outputs i then
      (R).reads.scores false ((R).realPath t) i-mind.reads.actionBar else -1) = _
    rw [action_bar]
  let srch := ((S).search j.val).reindex hguard rfl rfl
  obtain ⟨t,ht,i,hi,he⟩ := delayed_binary mind.reads.outputs (3/10) 100000000
    queryLength (1/100000) (queryStart j) ((S).release j.val) horizon
    (targetsAt changed j) (needsAt j)
    (fun t i ↦ (R).reads.scores false ((R).realPath t) i) srch hr
    (window_horizon j).le
    (by
      intro t hrt hta i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      exact before t hrt hta k)
    (by
      intro t ht i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [targets_command,needs_command]
      exact query_score G hG changed ω hω j ht k)
    (command 0) (output_command _) (by norm_num [queryLength])
    (by rw [targets_command,needs_command]; exact binary_deadline changed j)
  obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
  exact ⟨t,ht,k,by simpa only [srch,NativeSearch.reindex_event] using he⟩

end
end MindFormal.CashDirect
