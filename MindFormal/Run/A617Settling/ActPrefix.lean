import MindFormal.Run.RetellingSeparation.PastCount
set_option linter.style.header false

/-! Exact strict-past counts at a native act and before its next release. -/
namespace MindFormal.A617Settling
noncomputable section
open Set RetainedClock
attribute [local instance] Classical.propDecidable

theorem native_past_count_at_hit {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause : ℝ} (S : NativeSchedule g f H pause) {m : ℕ} {r : ℝ} {i : Fin N}
    (he : (S.search m).event = some (r, i)) :
    nextIndex (actionPast r (nativeActionHistory S)) = m := by
  let h := actionPast r (nativeActionHistory S)
  have hc := nativeActionHistory_chronological S
  have hm : ((nativeActionHistory S).val m).2 = Sum.inl i := by
    simp [nativeActionHistory, he]
  have htime : ((nativeActionHistory S).val m).1 = r := by
    simp [nativeActionHistory, he]
  have hempty : (h.val m).2 = Sum.inr () := by
    simp [h, actionPast, nativeActionHistory, he, emptyActionSlot]
  have hle : nextIndex h ≤ m := by
    by_contra hn
    exact nextIndex_minimal h (by omega) hempty
  have hge : m ≤ nextIndex h := by
    by_contra hn
    obtain ⟨c, hocc⟩ := hc.2.2.1 (nextIndex h) m i (by omega) hm
    have ht := hc.2.1 (nextIndex h) m c i (by omega) hocc hm
    rw [htime] at ht
    have hne := nextIndex_empty h
    have heq : (h.val (nextIndex h)).2 = Sum.inl c := by
      change (if ((nativeActionHistory S).val (nextIndex h)).1 < r then
        (nativeActionHistory S).val (nextIndex h) else emptyActionSlot (Fin N)).2 = _
      rw [ite_eq_left ht]
      exact hocc
    rw [heq] at hne
    contradiction
  exact le_antisymm hle hge

end
end MindFormal.A617Settling
