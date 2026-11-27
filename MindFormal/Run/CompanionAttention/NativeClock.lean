/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteAndRace
import MindFormal.Equations.CompanionAttention.NativeRace

/-! The two literal clocks read from the complete native process, including
the inherited release and both awareness and score qualification. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

abbrev nativeClock (a : A) (H : ℝ≥0) (ω : Ω) (c : Bool) :=
  carriedPathSchedule (E.observed.member a).reads (E.observed.member a).pause
    (E.observed.pause_positive a) (E.observed.release a ω) H.coe_nonneg
    (processPath (E.observed.continuous a) H ω) c

def nativeScore (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).reads.attention
    (physicalReadState i (physicalRetract (E.observed.path a t ω)))

def nativeGuard (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).reads.guards true (physicalRetract (E.observed.path a t ω)) i

theorem native_clock_guard (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    residualGuard (E.observed.release a ω true)
        (fun u ↦ (E.observed.member a).reads.guards true
          ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
            H.coe_nonneg u)) t i =
      min (nativeGuard E a ω i t.toNNReal) (t - E.observed.release a ω true) := by
  unfold residualGuard
  dsimp only
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  rfl

theorem native_clock_score (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    (E.observed.member a).reads.scores true
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
          H.coe_nonneg t) i = nativeScore E a ω i t.toNNReal := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  rfl

theorem native_guard_actual : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0) (i : Fin (N a)),
    nativeGuard E a ω i t =
      min (mindActivity (E.observed.path a t ω) i -
        (E.observed.member a).reads.awarenessBar)
        (nativeScore E a ω i t - (E.observed.member a).reads.attentionBar) := by
  filter_upwards [E.observed.physical] with ω hp a t i
  change min (mindActivity (physicalRetract (E.observed.path a t ω)).val i - _) _ = _
  rw [physicalRetract_of_physical (hp a t)]
  rfl

theorem native_clock_record (a : A) (H : ℝ≥0) (ω : Ω) (c : Bool) (k : ℕ) :
    (E.observed.records H ω a c).val.val k =
      match ((nativeClock E a H ω c).search k).event with
      | none => emptyActionSlot (Fin (N a))
      | some p => (p.1, Sum.inl p.2) := by
  simp only [ObservedContinuation.records, carriedProcRecords, carriedPathRecords,
    nativeClock, carriedPathRecord, nativeActionHistory]
  cases ((carriedPathSchedule (E.observed.member a).reads
    (E.observed.member a).pause (E.observed.pause_positive a) (E.observed.release a ω)
    H.coe_nonneg (processPath (E.observed.continuous a) H ω) c).search k).event <;> rfl

def nativeSelectionCount (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℕ :=
  {k : ℕ | ((E.observed.records H ω a true).val.val k).2 = Sum.inl i}.ncard

theorem native_clock_count (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    nativeSelectionCount E a H ω i =
      {k : ℕ | ∃ t, ((nativeClock E a H ω true).search k).event = some (t, i)}.ncard := by
  unfold nativeSelectionCount
  congr 1
  ext k
  change (((E.observed.records H ω a true).val.val k).2 = Sum.inl i) ↔ _
  rw [native_clock_record E a H ω true k]
  cases he : ((nativeClock E a H ω true).search k).event with
  | none => simp [emptyActionSlot, he]
  | some p =>
    rcases p with ⟨t, j⟩
    simp [he]

theorem native_clock_pulse (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a))
    (t : ℝ≥0) (ht : t ≤ H) (hrem : E.observed.pulseRemaining a ω i ≤ t) :
    E.observed.rawMode t ω a i = nativeFocusPulse (nativeClock E a H ω true) t i := by
  have hh : (E.observed.records H ω a true).val =
      nativeActionHistory (nativeClock E a H ω true) := by
    apply Subtype.ext
    funext k
    rw [native_clock_record E a H ω true k]
    simp only [nativeActionHistory]
    cases ((nativeClock E a H ω true).search k).event <;> rfl
  rw [E.observed.rawMode_horizon ht ω]
  change residualPulse _ _ _ (t : ℝ) i = _
  rw [residualPulse_expired (E.observed.pulseRemaining a ω)
    ((E.observed.member a).pause true) (E.observed.records H ω a true).val
    (t : ℝ) i (by exact_mod_cast hrem), hh, historyPulse_native]

end
end MindFormal.CompanionAttention
