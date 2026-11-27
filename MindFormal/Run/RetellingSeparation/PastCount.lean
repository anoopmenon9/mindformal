import MindFormal.Run.ResidualClockIdentity
import MindFormal.Run.HistorySplice
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set RetainedClock
attribute [local instance] Classical.propDecidable

/-- A verified native act determines the strict-past count until its next
release. The endpoint at that next release still excludes the new act. -/
theorem native_past_count_of_hit {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule g f H pause)
    {m : ℕ} {r t : ℝ} {i : Fin N}
    (he : (S.search m).event = some (r, i)) (hr : r < t) (ht : t ≤ r + pause) :
    nextIndex (actionPast t (nativeActionHistory S)) = m+1 := by
  let h := actionPast t (nativeActionHistory S)
  have hc : ChronologicalHistory h :=
    actionPast_chronological (nativeActionHistory_chronological S) t
  have hm : (h.val m).2 = Sum.inl i := by
    simp [h,actionPast,nativeActionHistory,he,hr]
  have hnext : (h.val (m+1)).2 = Sum.inr () := by
    cases hn : (S.search (m+1)).event with
    | none => simp [h,actionPast,nativeActionHistory,hn,emptyActionSlot]
    | some p =>
      have hs := native_event_separated S (by omega : m < m+1) he hn
      have hnott : ¬p.1 < t := not_lt.mpr (ht.trans hs)
      simp [h,actionPast,nativeActionHistory,hn,hnott,emptyActionSlot]
  have hle : nextIndex h ≤ m+1 := by
    by_contra hh
    exact nextIndex_minimal h (by omega : m+1 < nextIndex h) hnext
  have hgt : m < nextIndex h := by
    by_contra hh
    have hz := chronological_after_next hc (le_of_not_gt hh)
    rw [hz] at hm
    contradiction
  change nextIndex h = m+1
  omega

end
end MindFormal.RetellingSeparation
