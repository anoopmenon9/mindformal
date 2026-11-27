/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.CompanionBounds.QuietReads
import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.A617Judgment.BoundedNative
import MindFormal.Run.CompanionBounds.Awareness
import MindFormal.Run.GroupsWorld.NativeMargins

/-! A constructed globally continuing admitted native corner with positive
activity noise, recurrent raw awareness, and no focus or action marks.
The world emits zero and both reads are constant zero with bars one. -/

namespace MindFormal.CompanionBounds.Quiet
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld PageReductions
open scoped NNReal

/-- All primitive rates and permitted noise rows are strictly positive. -/
def parameters : Flat.Parameters 1 where
  activity := ⟨1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1 / 2
  focus := 1
  residue := 0
  gain := 1
  rate := 1
  saturated := false
  κ := 0
  awareness := 1
  attention := 1
  action := 1
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ 1
  source := id
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ _ ↦ le_rfl

def mind := withQuietReads (Flat.mind parameters)

theorem admitted : InstanceAdmission mind := quietReads_admission (Flat.admission parameters)

def constantNoise : ConstantInstanceNoise mind := ⟨Flat.matrix parameters, fun _ ↦ rfl⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

def world : PrimitiveWorld μ ℱ (fun _ : Unit ↦ mind.sensed) where
  emit _ _ _ := 0
  joint := measurable_const
  progressive _ := measurable_const
  common_bound := .of_forall fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  nonnegative _ _ _ := le_rfl
  off_sensed _ _ _ _ _ _ := rfl

def group : PrimitiveGroup μ ℱ Unit (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Unit) (fun _ ↦ Unit) (Flat.Coord 1) where
  member _ := mind
  admission _ := hsAdmissionOfConstant admitted constantNoise
  start _ _ := 0
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world

variable [ℱ.IsRightContinuous] {B : Flat.Coord 1 → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

def continuation : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ)) hB :=
  Classical.choice (group.exists_native_continuation hB hnull)

def regulator : (continuation hB hnull).Regulator :=
  Classical.choice ((continuation hB hnull).exists_regulator hnull)

theorem input_zero (t : ℝ≥0) (ω : Ω) :
    (continuation hB hnull).rawInput t ω () = 0 := by
  rw [(continuation hB hnull).rawInput_horizon (le_refl t) ω]
  rfl

/-- Actual native equations, minimal push and causal receipts are constructed
from primitive data, rather than supplied as a desired quiet outcome. -/
def experiment : CompleteExperiment (A := Unit) (N := fun _ ↦ 1) (n := fun _ ↦ 1)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A617Judgment.BoundedNative.complete (regulator hB hnull) 0 (fun _ ↦ rfl)
    (fun t ω ↦ by rw [input_zero]; simp)

/-- Neither native clock can qualify: their actual guards are bounded by -1. -/
theorem records_empty (H : ℝ≥0) (ω : Ω) (c : Bool) (k : ℕ) :
    ((experiment hB hnull).observed.records H ω () c).val.val k =
      emptyActionSlot (Fin 1) := by
  apply ObservedContinuation.native_defers
  intro t _ j
  unfold ObservedContinuation.nativeGuard
  have hm : (experiment hB hnull).observed.member () = mind := rfl
  rw [hm]
  cases c
  · norm_num [mind, withQuietReads, quietReads, PhysicalNativeReads.guards]
  · change min _ (0 - 1 : ℝ) < 0
    exact (min_le_right _ _).trans_lt (by norm_num)

/-- The same actual experiment crosses the awareness bar arbitrarily late. -/
theorem awareness : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0,
    s ≤ t ∧ 1 < GivenCompleteHistory.activity (experiment hB hnull).observed () t ω 0 := by
  apply native_constant_awareness (experiment hB hnull) () 0
    (Flat.matrix parameters (.inr (.inl 0)))
  · change 0 < ∑ j, (Flat.matrix parameters (.inr (.inl 0)) j) ^ 2
    simp [Flat.matrix, parameters]
  · intros
    rfl
  · rfl
  · rfl

end
end MindFormal.CompanionBounds.Quiet
