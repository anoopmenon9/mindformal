import MindFormal.Example.ChanceControls.NativeClock
import MindFormal.Example.ChanceControls.QueryScores
import MindFormal.Run.CashDirect.DelayedRace
set_option linter.style.header false

/-! Actual eligible first acts of the two PC1 controls and the unchanged
route after numerals. The full native search supplies the priority test. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

def targetsAt (z : Preparation) (b : Bool) (q : Fin 3) (i : Content) : ℝ :=
  if h : i.val < 2 then Arithmetic.target (control z) q (position b ⟨i.val,h⟩) else 0

theorem targets_command (z : Preparation) (b : Bool) (q : Fin 3) (i : Fin 2) :
    targetsAt z b q (command i) = Arithmetic.target (control z) q (position b i) := by
  simp [targetsAt, command, i.isLt]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω
local notation "S" => PhysicalGlobalData.native R horizon false

theorem critical_first (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1),
      ((S).search j.val).event = some (t,command (position (side p j)
        (Arithmetic.controlWinner (control z) q))) := by
  have hguard : (fun t i ↦ (R).reads.guards false ((R).realPath t) i) =
      fun t i ↦ if mind.reads.outputs i then
        (R).reads.scores false ((R).realPath t) i-1/20 else -1 := by
    funext t i
    change (if mind.reads.outputs i then
      (R).reads.scores false ((R).realPath t) i-mind.reads.actionBar else -1) = _
    rw [action_bar]
  let srch := ((S).search j.val).reindex hguard rfl rfl
  have hc := native_clock G hG z p ω hω j
  have hm := Arithmetic.race_margins (control z) q
  obtain ⟨t,ht,he⟩ := CashDirect.delayed_first mind.reads.outputs (1/20) 1 1
    Arithmetic.scoreAllowance (queryStart j) ((S).release j.val) horizon
    (targetsAt z (side p j) q) (fun _ ↦ 1/20)
    (fun t i ↦ (R).reads.scores false ((R).realPath t) i) srch hc.1
    (by change queryStart j+1 ≤ (5000001 : ℝ); exact (query_horizon j).2.le)
    (by norm_num) hm.1.le (fun _ _ ↦ hm.2.1)
    (by
      intro t hrt hta i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      exact hc.2.1 t hrt hta k)
    (by
      intro t ht i hi
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [targets_command]
      have he := query_score G hG z p ω hω hz j q hq ht (position (side p j) k)
      simpa only [position_involutive, add_sub_cancel_right] using he)
    (command (position (side p j) (Arithmetic.controlWinner (control z) q)))
    (output_command _) (by norm_num)
    (by
      rw [targets_command, position_involutive]
      exact hm.2.2.1.le)
    (by
      intro i hne hi _
      obtain ⟨k,rfl⟩ := (outputs_iff i).mp hi
      rw [targets_command, targets_command, position_involutive]
      apply hm.2.2.2 (position (side p j) k)
      intro hk
      apply hne
      have hh := congrArg (position (side p j)) hk
      rw [position_involutive] at hh
      exact congrArg command hh)
  exact ⟨t,ht,by simpa only [srch, NativeSearch.reindex_event] using he⟩

theorem critical_record (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) :
    ∃ t ∈ Icc (queryStart j) (queryStart j+1),
      (experiment G hG z p).supportRecord horizon false j.val ω =
        (t, Sum.inl (command (position (side p j)
          (Arithmetic.controlWinner (control z) q)))) := by
  obtain ⟨t,ht,he⟩ := critical_first G hG z p ω hω hz j q hq
  exact ⟨t,ht,((experiment G hG z p).support_record_event_iff
    horizon false j.val ω t _).mpr he⟩

end
end MindFormal.ChanceControls.Native
