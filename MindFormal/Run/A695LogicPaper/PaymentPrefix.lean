import MindFormal.Run.A595Paper.History

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set A595Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A later physical horizon preserves the entire strict-past native
record at a committed deadline, including both endpoint conventions.
This is a deterministic prefix identity on one global run, not a restart. -/
theorem committed_history_compatible {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) (t : ℝ) (ht : t ≤ H) (c : Bool) :
    actionPast t (nativeActionHistory (G.native H c))=
      actionPast t (nativeActionHistory (G.native K c)) := by
  apply Subtype.ext
  funext j
  have hc : ((G.native H c).search j).event=
      censorNativeEvent H ((G.native K c).search j).event := by
    rw [physicalGlobal_native_event,physicalGlobal_native_event]
    exact physicalGlobal_event_censor G H K h c j
  cases he : ((G.native K c).search j).event with
  | none => simp [actionPast,nativeActionHistory,hc,he,censorNativeEvent,emptyActionSlot]
  | some q =>
    by_cases hq : q.1 ≤ H
    · simp [actionPast,nativeActionHistory,hc,he,censorNativeEvent,hq]
    · have hn : ¬q.1<t:=not_lt_of_ge (ht.trans (le_of_not_ge hq))
      simp [actionPast,nativeActionHistory,hc,he,censorNativeEvent,hq,hn,emptyActionSlot]

end
end MindFormal.A695LogicPaper.PaperGames
