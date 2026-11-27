import MindFormal.Run.ResidualState
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace RetainedClock
theorem nextIndex_empty {C : Type*} (h : FiniteActionHistory C) :
    (h.val (nextIndex h)).2 = Sum.inr () := Nat.find_spec (exists_empty h)

theorem nextIndex_minimal {C : Type*} (h : FiniteActionHistory C) {k : ℕ}
    (hk : k < nextIndex h) : (h.val k).2 ≠ Sum.inr () := Nat.find_min (exists_empty h) hk

variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}

theorem native_hit_before_next (s : NativeSchedule guard score H pause)
    {k : ℕ} {t : ℝ} {i : Fin N} (hk : (s.search k).event = some (t, i)) :
    k < nextIndex (nativeActionHistory s) := by
  have hn : (s.search (nextIndex (nativeActionHistory s))).event = none := by
    have he := nextIndex_empty (nativeActionHistory s)
    change (match (s.search (nextIndex (nativeActionHistory s))).event with
      | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).2 = Sum.inr () at he
    cases hv : (s.search (nextIndex (nativeActionHistory s))).event with
    | none => rfl
    | some p => simp [hv] at he
  by_contra h
  have hnone := native_terminal_after s _ k (le_of_not_gt h) hn
  rw [hk] at hnone
  contradiction

theorem native_last_exists (s : NativeSchedule guard score H pause)
    (hn : nextIndex (nativeActionHistory s) ≠ 0) :
    ∃ t i, (s.search (nextIndex (nativeActionHistory s) - 1)).event = some (t,i) := by
  have hi := nextIndex_minimal (nativeActionHistory s)
    (show nextIndex (nativeActionHistory s) - 1 < nextIndex (nativeActionHistory s) by omega)
  change (match (s.search (nextIndex (nativeActionHistory s) - 1)).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).2 ≠ Sum.inr () at hi
  cases hv : (s.search (nextIndex (nativeActionHistory s) - 1)).event with
  | none => simp [hv, emptyActionSlot] at hi
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- After the endpoint, no earlier focus can still be live. This proves
that the duration decoder really can discard every earlier selection. -/
theorem native_future_pulse_last (s : NativeSchedule guard score H pause)
    (t : ℝ) (ht : H ≤ t) (i : Fin N) :
    historyPulse pause (nativeActionHistory s) t i =
      if nextIndex (nativeActionHistory s) ≠ 0 ∧
        ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).2 = Sum.inl i ∧
        t < ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).1 + pause
      then 1 else 0 := by
  rw [historyPulse_native]
  unfold nativeFocusPulse
  congr 1
  apply propext
  constructor
  · rintro ⟨k, u, hk, _, hlu⟩
    have hklt := native_hit_before_next s hk
    have hn : nextIndex (nativeActionHistory s) ≠ 0 := by omega
    obtain ⟨v, j, hj⟩ := native_last_exists s hn
    have he : k = nextIndex (nativeActionHistory s) - 1 := by
      by_contra hne
      have hsep := native_event_separated s
        (show k < nextIndex (nativeActionHistory s) - 1 by omega) hk hj
      have hv := (s.search _).attained v j hj
      linarith
    rw [he] at hk
    have hslot : (nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1) =
        (u, Sum.inl i) := by
      change (match (s.search (nextIndex (nativeActionHistory s) - 1)).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) = _
      rw [hk]
    exact ⟨hn, by rw [hslot], by simpa only [hslot] using hlu⟩
  · rintro ⟨hn, hi, ht'⟩
    obtain ⟨u, j, hj⟩ := native_last_exists s hn
    have hslot : (nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1) =
        (u, Sum.inl j) := by
      change (match (s.search (nextIndex (nativeActionHistory s) - 1)).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) = _
      rw [hj]
    have hji : j = i := by simpa only [hslot, Sum.inl.injEq] using hi
    subst j
    refine ⟨_, u, hj, ((s.search _).attained u i hj).2.1.trans ht, ?_⟩
    simpa only [hslot] using ht'

/-- The retained focus durations reproduce the entire remaining old
pulse at every future elapsed time, not just its on/off value at the cut. -/
theorem remainingPulse_identity (s : NativeSchedule guard score H pause)
    (enter : Fin N → ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse enter pause (nativeActionHistory s) (H + t) i =
      if t < remainingPulse H pause enter (nativeActionHistory s) i then 1 else 0 := by
  rw [residualPulse, native_future_pulse_last s (H+t) (by linarith) i]
  unfold remainingPulse
  by_cases hlast : nextIndex (nativeActionHistory s) ≠ 0 ∧
      ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).2 = Sum.inl i
  · have hn0 := hlast.1
    have hi := hlast.2
    simp only [ne_eq, hn0, hi, not_false_eq_true, true_and, and_true, ite_true,
      NNReal.coe_max, Real.coe_toNNReal']
    have he : t < max (max ((enter i : ℝ) - H) 0)
        (max (((nativeActionHistory s).val
          (nextIndex (nativeActionHistory s) - 1)).1 + pause - H) 0) ↔
        H + t < enter i ∨ H + t <
          ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).1 + pause := by
      simp only [lt_max_iff]
      constructor
      · intro h
        rcases h with (h | h) | (h | h)
        · exact Or.inl (by linarith)
        · linarith
        · exact Or.inr (by linarith)
        · linarith
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inl (by linarith))
        · exact Or.inr (Or.inl (by linarith))
    simp only [he]
    split_ifs <;> norm_num <;> tauto
  · have hn : ¬ (nextIndex (nativeActionHistory s) ≠ 0 ∧
        ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).2 = Sum.inl i ∧
        H + t < ((nativeActionHistory s).val (nextIndex (nativeActionHistory s) - 1)).1 + pause) :=
      fun h ↦ hlast ⟨h.1,h.2.1⟩
    simp only [hlast, hn, ite_false, max_zero, Real.coe_toNNReal']
    have he : t < max ((enter i : ℝ) - H) 0 ↔ H + t < enter i := by
      simp only [lt_max_iff]
      constructor
      · intro h
        rcases h with h | h <;> linarith
      · intro h
        exact Or.inl (by linarith)
    simp only [he]
    split_ifs <;> norm_num

end RetainedClock
end
end MindFormal
