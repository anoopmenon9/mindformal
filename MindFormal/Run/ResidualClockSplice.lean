import MindFormal.Run.ActMemorySplice
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace RetainedClock

/-- Decode the last release of an appended record. Empty future records
retain the old release; nonempty futures translate their last release. -/
theorem release_join {C : Type*} (ρ c : ℝ) (past future : FiniteActionHistory C) :
    release ρ (joinHistory c past future) =
      if nextIndex future = 0 then release ρ past else c + release ρ future := by
  unfold release
  rw [nextIndex_joinHistory]
  by_cases hf : nextIndex future = 0
  · simp only [hf, add_zero, ite_true]
    by_cases hp : nextIndex past = 0
    · simp [hp]
    · simp [hp, joinHistory, show nextIndex past - 1 < nextIndex past by omega]
  · have hn : nextIndex past + nextIndex future ≠ 0 := by omega
    have hk : ¬nextIndex past + nextIndex future - 1 < nextIndex past := by omega
    have hs : nextIndex past + nextIndex future - 1 - nextIndex past =
        nextIndex future - 1 := by omega
    obtain ⟨i, hi⟩ : ∃ i, (future.val (nextIndex future - 1)).2 = .inl i := by
      cases he : (future.val (nextIndex future - 1)).2 with
      | inl i => exact ⟨i, rfl⟩
      | inr u => cases u; exact False.elim (nextIndex_minimal future (by omega) he)
    simp only [hf, hn, ite_false, joinHistory, hk, hs, shiftActionSlot, hi]
    ring

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- The unfinished pulse at the original endpoint equals the segment's
decoded endpoint pulse. This includes old pulses, new events and expiry. -/
theorem remainingPulse_splice (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    remainingPulse H ρ 0 (nativeActionHistory S) =
      remainingPulse (H - c) ρ
        (remainingPulse c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
          (nativeActionHistory F) := by
  funext i
  have he (t : ℝ≥0) :
      (if (t : ℝ) < remainingPulse H ρ 0 (nativeActionHistory S) i then (1 : ℝ) else 0) =
      (if (t : ℝ) < remainingPulse (H-c) ρ
        (remainingPulse c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
          (nativeActionHistory F) i then (1 : ℝ) else 0) := by
    have ha := remainingPulse_identity S 0 t t.coe_nonneg i
    rw [residualPulse_expired _ _ _ _ _
      (by simpa using add_nonneg (hc0.trans hc) t.coe_nonneg)] at ha
    have hb := remainingPulse_identity F
      (remainingPulse c ρ 0 (nativeActionHistory (S.closedPrefix c hc))) t t.coe_nonneg i
    have hs := future_pulse S c hc0 hc hg F (H-c+t) (by linarith [t.coe_nonneg]) i
    rw [show c + (H-c+t) = H+t by ring] at hs
    exact ha.symm.trans (hs.trans hb)
  apply le_antisymm
  · by_contra h
    have hl := lt_of_not_ge h
    have ht := he (remainingPulse (H-c) ρ
      (remainingPulse c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (nativeActionHistory F) i)
    simp only [NNReal.coe_lt_coe.mpr hl, lt_self_iff_false, ite_true, ite_false] at ht
    norm_num at ht
  · by_contra h
    have hl := lt_of_not_ge h
    have ht := he (remainingPulse H ρ 0 (nativeActionHistory S) i)
    simp only [NNReal.coe_lt_coe.mpr hl, lt_self_iff_false, ite_true, ite_false] at ht
    norm_num at ht

/-- Both native refractory clocks compose across a cut with their actual
entering release. A future event cannot precede that release. -/
theorem remainingRelease_splice (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H)
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H))
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    remainingRelease H ρ 0 (nativeActionHistory S) =
      remainingRelease (H-c) ρ
        (remainingRelease c ρ 0 (nativeActionHistory (S.closedPrefix c hc)))
          (nativeActionHistory F) := by
  let past := nativeActionHistory (S.closedPrefix c hc)
  let future := nativeActionHistory F
  have hp : 0 ≤ release ρ past := by
    rw [release_native]
    exact native_next_release_nonneg _
  have hs : 0 ≤ release ρ (nativeActionHistory S) := by
    rw [release_native]
    exact native_next_release_nonneg _
  have hj := native_joinHistory S c hc0 hc hg F
  have hr := release_join ρ c past future
  rw [hj] at hr
  change remainingRelease H ρ 0 (nativeActionHistory S) =
    remainingRelease (H-c) ρ (remainingRelease c ρ 0 past) future
  by_cases hf : nextIndex future = 0
  · rw [ite_eq_left hf] at hr
    have hz : release ρ future = 0 := by simp only [release, hf, ite_true]
    apply NNReal.eq
    simp only [remainingRelease, NNReal.coe_zero, max_eq_right hp,
      hr, hz, Real.coe_toNNReal']
    rw [max_eq_left (le_max_right _ _)]
    rcases le_total (release ρ past - c) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : 0 - (H-c) ≤ 0),
        max_eq_right (by linarith : release ρ past - H ≤ 0)]
    · rw [max_eq_left h]
      congr 1
      ring
  · rw [ite_eq_right hf] at hr
    obtain ⟨t, i, hi⟩ := native_last_exists F hf
    have ht := ((residualGuard_qualifies _ _ _ _).mp ((F.search _).attained t i hi).2.2).1
    have hfr : release ρ future = t + ρ := by
      unfold release
      rw [ite_eq_right hf]
      change (match (F.search (nextIndex future - 1)).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).1 + ρ = _
      rw [hi]
    have hle : (remainingRelease c ρ 0 past : ℝ) ≤ release ρ future := by
      rw [hfr]
      linarith [S.positive_pause]
    change (max (0 : ℝ) (release ρ (nativeActionHistory S)) - H).toNNReal =
      (max (remainingRelease c ρ 0 past : ℝ) (release ρ future) - (H-c)).toNNReal
    rw [max_eq_right hs, max_eq_right hle, hr]
    congr 1
    ring

end RetainedClock
end
end MindFormal
