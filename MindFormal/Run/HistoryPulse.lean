import MindFormal.Run.NativeHistory
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 02.12: half-open attention windows from a prescribed finite history.
The native induction proves that the final history is the actual focus record. -/
def historyPulse {C : Type*} (pause : ℝ) (h : FiniteActionHistory C)
    (t : ℝ) (i : C) : ℝ :=
  if ∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1 + pause
    then 1 else 0

/-- 02.12: for any finite content type, finite history and real pause, its
attention path is measurable on real time. Countable unions of the explicit
half-open windows prove this without any native-run premise. This supplies
prescribed modes to the constant-amplitude physical solver. -/
theorem historyPulse_measurable {C : Type*}
    (pause : ℝ) (h : FiniteActionHistory C) : Measurable (historyPulse pause h) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hi : (h.val k).2 = Sum.inl i
  · convert (measurableSet_Ici.inter measurableSet_Iio :
        MeasurableSet (Ici (h.val k).1 ∩ Iio ((h.val k).1 + pause))) using 1
    ext t
    simp [hi]
  · simp only [hi, false_and, ofPred_false, MeasurableSet.empty]

/-- 02.12: every prescribed-history pulse coordinate is binary, including
overlapping windows and arbitrary real time/pause. Native nonoverlap is proved
separately. No history validity or stochastic hypothesis is needed for this
constant-amplitude coefficient-domain fact. -/
theorem historyPulse_binary {C : Type*} (pause : ℝ) (h : FiniteActionHistory C)
    (t : ℝ) (i : C) : historyPulse pause h t i ∈ ({0,1} : Set ℝ) := by
  unfold historyPulse
  split_ifs <;> simp

/-- 02.12: for arbitrary finite typed histories agreeing strictly before a,
their pulses agree at every t<a. An active window starts no later than t, so
its label/time survives strict-past restriction. This is the causal input fact
used by the constant-additive solver; equality at a is deliberately unnecessary. -/
theorem historyPulse_before {C : Type*} (pause : ℝ) (h k : FiniteActionHistory C)
    {a t : ℝ} (he : actionPast a h = actionPast a k) (ht : t < a) :
    historyPulse pause h t = historyPulse pause k t := by
  have hp (h k : FiniteActionHistory C) (he : actionPast a h = actionPast a k) (i : C) :
      (∃ j, (h.val j).2 = Sum.inl i ∧ (h.val j).1 ≤ t ∧ t < (h.val j).1 + pause) →
      ∃ j, (k.val j).2 = Sum.inl i ∧ (k.val j).1 ≤ t ∧ t < (k.val j).1 + pause := by
    rintro ⟨j, hj, hle, hlt⟩
    have hja : (h.val j).1 < a := hle.trans_lt ht
    have hslot := congrArg (fun v : FiniteActionHistory C ↦ v.val j) he
    simp only [actionPast, hja, ite_true] at hslot
    by_cases hka : (k.val j).1 < a
    · rw [ite_eq_left hka] at hslot
      exact ⟨j, by simpa [← hslot] using hj, by simpa [← hslot] using hle,
        by simpa [← hslot] using hlt⟩
    · rw [ite_eq_right hka] at hslot
      rw [hslot] at hj
      simp [emptyActionSlot] at hj
  funext i
  have hi := iff_of_eq (propext (Iff.intro (hp h k he i) (hp k h he.symm i)))
  simp only [historyPulse, hi]

/-- 02.12: the prescribed-history attention equals exactly the native
half-open pulse when its history is the schedule's full timed record. Finite
labels and any NativeSchedule suffice; hence the coupled induction's records
determine the very q used in the constant-amplitude physical equation. -/
theorem historyPulse_native {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) :
    historyPulse pause (nativeActionHistory s) = nativeFocusPulse s := by
  funext t i
  have he : (∃ k, ((nativeActionHistory s).val k).2 = Sum.inl i ∧
      ((nativeActionHistory s).val k).1 ≤ t ∧ t < ((nativeActionHistory s).val k).1 + pause) ↔
      ∃ k u, (s.search k).event = some (u,i) ∧ u ≤ t ∧ t < u+pause := by
    constructor
    · rintro ⟨k, hi, hle, hlt⟩
      cases hk : (s.search k).event with
      | none => simp [nativeActionHistory, hk, emptyActionSlot] at hi
      | some p =>
        have hpi : p.2 = i := by simpa [nativeActionHistory, hk] using hi
        exact ⟨k,p.1,by simpa only [← hpi, Prod.mk.eta] using hk,
          by simpa [nativeActionHistory,hk] using hle,
          by simpa [nativeActionHistory,hk] using hlt⟩
    · rintro ⟨k,u,hk,hle,hlt⟩
      exact ⟨k, by simp [nativeActionHistory,hk],
        by simpa [nativeActionHistory,hk] using hle,
        by simpa [nativeActionHistory,hk] using hlt⟩
  simp only [historyPulse, nativeFocusPulse, he]

end
end MindFormal
