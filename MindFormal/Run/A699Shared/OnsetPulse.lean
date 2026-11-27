import MindFormal.Run.A699Shared.OnsetSearch
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Split actual half-open focus pulses using the strict preparatory
record. A selection exactly at onset contributes to the response pulse;
an older selection keeps its original expiry. This representation retains
the whole past and therefore does not need a finite-memory premise. -/
theorem historyPulse_strict_split {C : Type*} {h : FiniteActionHistory C}
    (c ρ t : ℝ) (i : C) :
    historyPulse ρ h (c + t) i =
      max (historyPulse ρ (actionPast c h) (c + t) i)
        (historyPulse ρ (onsetHistory c h) t i) := by
  have he : (∃ k, (h.val k).2 = .inl i ∧ (h.val k).1 ≤ c + t ∧
      c + t < (h.val k).1 + ρ) ↔
    (∃ k, ((actionPast c h).val k).2 = .inl i ∧ ((actionPast c h).val k).1 ≤ c + t ∧
      c + t < ((actionPast c h).val k).1 + ρ) ∨
    (∃ k, ((onsetHistory c h).val k).2 = .inl i ∧ ((onsetHistory c h).val k).1 ≤ t ∧
      t < ((onsetHistory c h).val k).1 + ρ) := by
    constructor
    · rintro ⟨k, hk, hkt, htk⟩
      by_cases hb : k < nextIndex (actionPast c h)
      · have hm := nextIndex_minimal (actionPast c h) hb
        have htime : (h.val k).1 < c := by
          by_contra ht
          simp only [actionPast, ht, ite_false, emptyActionSlot] at hm
          exact hm rfl
        have hp := (strictPast_slot c h k i).mpr ⟨htime, hk⟩
        exact Or.inl ⟨k, hp, by rwa [strictPast_occupied c h hp],
          by rwa [strictPast_occupied c h hp]⟩
      · have hind : nextIndex (actionPast c h) + (k - nextIndex (actionPast c h)) = k :=
          Nat.add_sub_of_le (le_of_not_gt hb)
        have hf : ((onsetHistory c h).val (k - nextIndex (actionPast c h))).2 = .inl i :=
          (onsetHistory_slot c h _ i).mpr (by rwa [hind])
        have htime := onsetHistory_time c h hf
        rw [hind] at htime
        exact Or.inr ⟨_, hf, by linarith, by linarith⟩
    · rintro (⟨k, hk, hkt, htk⟩ | ⟨k, hk, hkt, htk⟩)
      · exact ⟨k, ((strictPast_slot c h k i).mp hk).2,
          by rwa [strictPast_occupied c h hk] at hkt,
          by rwa [strictPast_occupied c h hk] at htk⟩
      · have htime := onsetHistory_time c h hk
        exact ⟨_, (onsetHistory_slot c h k i).mp hk, by linarith, by linarith⟩
  unfold historyPulse
  rw [he]
  by_cases hp : ∃ k, ((actionPast c h).val k).2 = .inl i ∧
    ((actionPast c h).val k).1 ≤ c + t ∧ c + t < ((actionPast c h).val k).1 + ρ
  · simp only [hp, true_or, ite_true]
    split_ifs <;> norm_num
  · simp only [hp, false_or, ite_false]
    split_ifs <;> norm_num

/-- Pre-existing entering pulses are retained in addition to every
selection made during preparation. The future's onset selection is added
once, with the original half-open expiry convention. -/
theorem residualPulse_strict_split {C : Type*} {h : FiniteActionHistory C}
    (enter : C → ℝ≥0) (c ρ t : ℝ) (i : C) :
    residualPulse enter ρ h (c + t) i =
      max (residualPulse enter ρ (actionPast c h) (c + t) i)
        (historyPulse ρ (onsetHistory c h) t i) := by
  rw [residualPulse, residualPulse, historyPulse_strict_split c ρ t i, max_assoc]

/-- The complete native future clock supplies the response pulse in the
split identity. This connects pulse transport to the proved earliest-hit
and priority transport, rather than to an arbitrary future record. -/
theorem native_onset_pulse {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g f H ρ) (enter : Fin N → ℝ≥0) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) (t : ℝ) (i : Fin N) :
    residualPulse enter ρ (nativeActionHistory S) (c + t) i =
      max (residualPulse enter ρ (actionPast c (nativeActionHistory S)) (c + t) i)
        (historyPulse ρ (nativeActionHistory F) t i) := by
  rw [onset_future_history S c hc0 hc F]
  exact residualPulse_strict_split enter c ρ t i

end
end MindFormal.A699Shared
