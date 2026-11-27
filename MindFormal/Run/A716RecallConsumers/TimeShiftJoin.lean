/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftObserved

/-! Strict preparatory records append to zero-inclusive elapsed histories. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RetainedClock
attribute [local instance] Classical.propDecidable

theorem joinHistory_strict_valid {C : Type*} (c : ℝ) (hc : 0 ≤ c)
    (past future : FiniteActionHistory C) (hp : ChronologicalHistory past)
    (hf : ChronologicalHistory future)
    (hpc : ∀ k i, (past.val k).2 = .inl i → (past.val k).1 < c)
    (hft : ∀ k i, (future.val k).2 = .inl i → 0 ≤ (future.val k).1) :
    ChronologicalHistory (joinHistory c past future) := by
  have slot (k : ℕ) (i : C) : ((joinHistory c past future).val k).2 = .inl i ↔
      if k < nextIndex past then (past.val k).2 = .inl i
      else (future.val (k - nextIndex past)).2 = .inl i := by
    simp only [joinHistory]
    split_ifs <;> simp_all [shiftActionSlot]
    split <;> simp_all [emptyActionSlot]
  have time (k : ℕ) (i : C) (hi : ((joinHistory c past future).val k).2 = .inl i) :
      ((joinHistory c past future).val k).1 =
        if k < nextIndex past then (past.val k).1
        else c + (future.val (k - nextIndex past)).1 := by
    rw [slot] at hi
    by_cases hk : k < nextIndex past
    · simp [joinHistory, hk]
    · simp only [hk, ite_false] at hi
      simp [joinHistory, hk, shiftActionSlot, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i hi
    rw [time k i hi]
    rw [slot] at hi
    split_ifs at hi ⊢ with hk
    · exact hp.1 k i hi
    · exact add_nonneg hc (hf.1 _ i hi)
  · intro k l i j hkl hi hj
    rw [time k i hi, time l j hj]
    rw [slot] at hi hj
    split_ifs at hi hj ⊢ with hk hl
    · exact hp.2.1 k l i j hkl hi hj
    · exact (hpc k i hi).trans_le (by linarith [hft _ j hj])
    · omega
    · linarith [hf.2.1 (k - nextIndex past) (l - nextIndex past) i j (by omega) hi hj]
  · intro k l j hkl hj
    rw [slot] at hj
    by_cases hk : k < nextIndex past
    · have he := nextIndex_minimal past hk
      cases hi : (past.val k).2 with
      | inl i => exact ⟨i, (slot k i).mpr (by simp [hk, hi])⟩
      | inr u => cases u; exact False.elim (he hi)
    · have hl : ¬l < nextIndex past := by omega
      simp only [hl, ite_false] at hj
      obtain ⟨i, hi⟩ := hf.2.2.1 (k - nextIndex past) (l - nextIndex past) j (by omega) hj
      exact ⟨i, (slot k i).mpr (by simp [hk, hi])⟩
  · intro k hi
    by_cases hk : k < nextIndex past
    · have he := nextIndex_minimal past hk
      exact False.elim (he (by simpa [joinHistory, hk] using hi))
    · simp only [joinHistory, hk, ite_false] at hi ⊢
      cases he : (future.val (k - nextIndex past)).2 with
      | inl i => simp [shiftActionSlot, he] at hi
      | inr u => simp [shiftActionSlot, he]


end
end MindFormal.A716RecallConsumers
