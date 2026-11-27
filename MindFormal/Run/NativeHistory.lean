import MindFormal.Run.ActionHistory
import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 02.12: turn the actual native timed record into the world's finite
typed history. Its finite support is derived from the refractory count cap. -/
def nativeActionHistory {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule guard score H pause) : FiniteActionHistory (Fin N) :=
  ⟨fun n ↦ match (s.search n).event with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1, Sum.inl p.2), by
    refine ⟨⌊H/pause⌋₊+1, fun k hk ↦ ?_⟩
    cases he : (s.search k).event with
    | none => simp only [he]
    | some p =>
      have := native_event_index_cap s he
      omega⟩

/-- 02.12: a deferring native slot forces every later slot to defer. This
extends the next-slot terminal rule by induction, with no separate assumption
of finite records or absence of holes. -/
theorem native_terminal_after {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (s : NativeSchedule guard score H pause)
    (n m : ℕ) (hnm : n ≤ m) (hn : (s.search n).event = none) :
    (s.search m).event = none := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih => exact s.terminal m ih

/-- 02.12: histories extracted from native schedules have nonnegative,
strictly increasing action times, canonical empty slots and no empty slot
before an occupied slot.
These world-domain properties follow from attainment, positive pause and the
terminal rule; chronological validity is not assumed. -/
theorem nativeActionHistory_chronological {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (s : NativeSchedule guard score H pause) :
    ChronologicalHistory (nativeActionHistory s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c hn
    cases he : (s.search n).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hn
    | some p =>
      have hlo := native_event_time_lower s n p.1 p.2 he
      have hn0 : (0 : ℝ) ≤ (n : ℝ)*pause := mul_nonneg (Nat.cast_nonneg n) s.positive_pause.le
      simpa [nativeActionHistory, he] using hn0.trans hlo
  · intro n m c d hnm hn hm
    cases he : (s.search n).event with
    | none => simp [nativeActionHistory, he, emptyActionSlot] at hn
    | some p =>
      cases hf : (s.search m).event with
      | none => simp [nativeActionHistory, hf, emptyActionSlot] at hm
      | some q =>
        have hsep := native_event_separated s hnm he hf
        have hlt : p.1 < q.1 := by linarith [s.positive_pause]
        simpa [nativeActionHistory, he, hf] using hlt
  · intro n m d hnm hm
    cases he : (s.search n).event with
    | none =>
      have hf := native_terminal_after s n m hnm.le he
      simp [nativeActionHistory, hf, emptyActionSlot] at hm
    | some p => exact ⟨p.2, by simp [nativeActionHistory, he]⟩
  · intro n hn
    cases he : (s.search n).event with
    | none => simp [nativeActionHistory, he]
    | some p => simp [nativeActionHistory, he] at hn

end
end MindFormal
