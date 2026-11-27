/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.GroupsWorld.NativeMargins

/-! Counts of the actual complete native focus and action records on the
closed horizon, including a possible initial or terminal hit. -/

namespace MindFormal.CompanionBounds
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Occupied slots in the physical run's native record, rather than events
introduced at reflection contacts or at observation boundaries. -/
def recordedIndices (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) : Set ℕ :=
  {k | ((r.records H ω a c).val.val k).2 ≠ (emptyActionSlot (Fin (N a))).2}

theorem native_record_count (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    (recordedIndices r H ω a c).Finite ∧
      (recordedIndices r H ω a c).ncard ≤ 1 + ⌊(H : ℝ) / (r.member a).pause c⌋₊ := by
  have he : recordedIndices r H ω a c =
      {k | ((r.nativeSchedule H ω a c).search k).event ≠ none} := by
    ext k
    rw [recordedIndices, mem_ofPred_eq, r.native_record_slot]
    change (match ((r.nativeSchedule H ω a c).search k).event with
      | none => emptyActionSlot (Fin (N a))
      | some p => (p.1, Sum.inl p.2)).2 ≠ _ ↔ _
    cases hk : ((r.nativeSchedule H ω a c).search k).event <;> simp [hk, emptyActionSlot]
  rw [he]
  exact native_schedule_finite_count (r.nativeSchedule H ω a c)

end
end MindFormal.CompanionBounds
