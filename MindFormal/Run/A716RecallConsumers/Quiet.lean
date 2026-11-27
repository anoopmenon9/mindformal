/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.GroupsWorld.CompleteNative

/-! Empty native records follow from the zero attention/output reads. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem quiet_records (a : A)
    (hguard : ∀ c (s : PhysicalState (N a) (n a) (V a) (Λ a)) i,
      (r.member a).reads.guards c s i < 0)
    (H : ℝ≥0) (ω : Ω) (c : Bool) :
    (r.records H ω a c).val = emptyHistory (Fin (N a)) := by
  apply Subtype.ext
  funext k
  change (carriedPathRecord (r.member a).reads (r.member a).pause (r.pause_positive a)
    (r.release a ω) H.coe_nonneg (processPath (r.continuous a) H ω) c).val k = _
  rw [carriedPathRecord_val]
  cases he : ((carriedPathSchedule (r.member a).reads (r.member a).pause
      (r.pause_positive a) (r.release a ω) H.coe_nonneg
      (processPath (r.continuous a) H ω) c).search k).event with
  | none => rfl
  | some p =>
    have hh := ((carriedPathSchedule (r.member a).reads (r.member a).pause
      (r.pause_positive a) (r.release a ω) H.coe_nonneg
      (processPath (r.continuous a) H ω) c).search k).attained p.1 p.2 he
    have hg := (residualGuard_qualifies _ _ _ _).mp hh.2.2
    exact False.elim (not_le.mpr (hguard c _ p.2) hg.2)

theorem quiet_mode (a : A)
    (hguard : ∀ c (s : PhysicalState (N a) (n a) (V a) (Λ a)) i,
      (r.member a).reads.guards c s i < 0)
    (hempty : ∀ ω i, r.pulseRemaining a ω i = 0)
    (t : ℝ≥0) (ω : Ω) : r.rawMode t ω a = 0 := by
  funext i
  unfold ObservedContinuation.rawMode
  rw [quiet_records r a hguard]
  simp [residualPulse, hempty, historyPulse, emptyHistory, emptyActionSlot,
    not_lt.mpr t.coe_nonneg]

end
end MindFormal.A716RecallConsumers
