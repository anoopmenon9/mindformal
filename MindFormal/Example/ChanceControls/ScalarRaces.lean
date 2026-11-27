import MindFormal.Example.ChanceControls.NativeClock
import MindFormal.Example.ChanceControls.ScalarScores
import MindFormal.Run.CashDirect.DelayedRace
set_option linter.style.header false

/-! Native acts of the separately prepared common additive calculation.
The same numeral information and response interface are retained. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

def scalarTargetsAt (b : Bool) (q : Fin 3) (i : Content) : ℝ :=
  if h : i.val < 2 then Arithmetic.scalarTarget q (position b ⟨i.val,h⟩) else 0

theorem scalar_targets_command (b : Bool) (q : Fin 3) (i : Fin 2) :
    scalarTargetsAt b q (command i) = Arithmetic.scalarTarget q (position b i) := by
  simp [scalarTargetsAt, command, i.isLt]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG 3 p) ω
local notation "S" => PhysicalGlobalData.native R horizon false

theorem scalar_first (hω : GoodRun G hG 3 p ω) (j : Trial)
    (q : Fin 3) (hq : pair p j = q.castAdd 7) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1),
      ((S).search j.val).event = some (t,command (position (side p j)
        ((0 : Fin 2)))) := by
  have hguard : (fun t i ↦ (R).reads.guards false ((R).realPath t) i) =
      fun t i ↦ if mind.reads.outputs i then
        (R).reads.scores false ((R).realPath t) i-1/20 else -1 := by
    funext t i
    change (if mind.reads.outputs i then
      (R).reads.scores false ((R).realPath t) i-mind.reads.actionBar else -1) = _
    rw [action_bar]
  let srch := ((S).search j.val).reindex hguard rfl rfl
  have hc := native_clock G hG 3 p ω hω j
  have hm := Arithmetic.scalar_margins q
  obtain ⟨t,ht,he⟩ := CashDirect.delayed_first mind.reads.outputs (1/20) 1 1
    Arithmetic.scoreAllowance (queryStart j) ((S).release j.val) horizon
    (scalarTargetsAt (side p j) q) (fun _ ↦ 1/20)
    (fun t i ↦ (R).reads.scores false ((R).realPath t) i) srch hc.1
    (by change queryStart j+1 ≤ (5000001 : ℝ); exact (query_horizon j).2.le)
    (by norm_num) (by norm_num [Arithmetic.scoreAllowance])
    (fun _ _ ↦ by norm_num [Arithmetic.scoreAllowance])
    (by
      intro t hrt hta i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      exact hc.2.1 t hrt hta k)
    (by
      intro t ht i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [scalar_targets_command]
      have he := scalar_query_score G hG p ω hω j q hq ht (position (side p j) k)
      simpa only [position_involutive, add_sub_cancel_right] using he)
    (command (position (side p j) ((0 : Fin 2))))
    (output_command _) (by norm_num)
    (by
      rw [scalar_targets_command, position_involutive]
      exact hm.1.le)
    (by
      intro i hne hi _
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [scalar_targets_command, scalar_targets_command, position_involutive]
      apply hm.2 (position (side p j) k)
      intro hk
      apply hne
      have hh := congrArg (position (side p j)) hk
      rw [position_involutive] at hh
      exact congrArg command hh)
  exact ⟨t,ht,by simpa only [srch, NativeSearch.reindex_event] using he⟩

theorem scalar_record (hω : GoodRun G hG 3 p ω) (j : Trial)
    (q : Fin 3) (hq : pair p j = q.castAdd 7) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1),
      (experiment G hG 3 p).supportRecord horizon false j.val ω =
        (t, Sum.inl (command (position (side p j)
          ((0 : Fin 2))))) := by
  obtain ⟨t,ht,he⟩ := scalar_first G hG p ω hω j q hq
  exact ⟨t,ht,((experiment G hG 3 p).support_record_event_iff
    horizon false j.val ω t _).mpr he⟩

end
end MindFormal.ChanceControls.Native
