/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftComplete
import MindFormal.Run.A716RecallConsumers.PreparationEvent
import MindFormal.Run.A716RecallConsumers.ProbeControls
import MindFormal.Tools.A716RecallConsumers.ProbabilityAllowance

/-! Preparation supplies the entry event of the same native probe. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {s H : ℝ≥0}

namespace PreparationData
variable (P : PreparationData E a s)

theorem elapsed_entry : ∃ good : Set Ω, MeasurableSet good ∧
    1 - P.εprep ≤ μ.real good ∧ ∀ ω ∈ good,
      ‖memoryState (elapsedExperiment E s) a 0 ω - P.reference s ∘ memoryIndex‖ ≤ P.δprep := by
  obtain ⟨good, hm, hmass, hg⟩ := P.native_event
  refine ⟨good, hm, ?_, ?_⟩
  · rw [measureReal_compl hm, probReal_univ] at hmass
    linarith
  · intro ω hω
    simpa only [memoryState, elapsedExperiment_path, add_zero] using (hg ω hω).2 s le_rfl

def entryEvent : Set Ω := P.elapsed_entry.choose

theorem entryEvent_measurable : MeasurableSet P.entryEvent := P.elapsed_entry.choose_spec.1

theorem entryEvent_mass : 1 - P.εprep ≤ μ.real P.entryEvent := P.elapsed_entry.choose_spec.2.1

theorem entryEvent_error (ω : Ω) (hω : ω ∈ P.entryEvent) :
    ‖memoryState (elapsedExperiment E s) a 0 ω - P.reference s ∘ memoryIndex‖ ≤ P.δprep :=
  P.elapsed_entry.choose_spec.2.2 ω hω

def probeData (C : ProbeControls (elapsedExperiment E s) a H (P.reference s) P.δprep) :
    ProbeData (elapsedExperiment E s) a H :=
  C.ofEntry P.entryEvent P.entryEvent_measurable P.εprep P.entryEvent_mass P.entryEvent_error

variable [DecidableEq J]

theorem prepared_bracket
    (C : ProbeControls (elapsedExperiment E s) a H (P.reference s) P.δprep)
    (i : Fin (N a)) {χ α b : ℝ} (j₀ : J)
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration (elapsedExperiment E s) a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (hb : 0 ≤ b) (hbpos : 0 < (P.probeData C).δT → 0 < b) :
    let D := P.probeData C
    let d := (E.observed.member a).activity
    let l := calibratedLength d.ν χ (D.refTarget i) α
    let z := calibratedTransform d.ν χ (D.refTarget i) (min (D.xstar i) α)
    let εY := calibratedDistanceAllowance d.ν χ α P.δprep D.δT H b
    let εtot := min 1 (D.εenv + calibratedFailureAllowance d.ν χ α D.δT H b)
    max 0 (reflectedPassage H (l + εY) z - εtot) ≤
      μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a (s + t) ω i} ∧
    μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a (s + t) ω i} ≤
      min 1 (reflectedPassage H (max (l - εY) 0) z + εtot) := by
  have he := (P.probeData C).probability_bracket i j₀ hα
    (by simpa only [elapsedExperiment, elapsedObserved_member] using hχ) hc hH
    (by simpa only [elapsedExperiment, elapsedObserved_member] using hψ) hb hbpos
  have hδ : (P.probeData C).δ₀ = P.δprep := rfl
  rw [hδ] at he
  simpa only [activity, elapsedExperiment, elapsedObserved_member, elapsedObserved_path] using he

end PreparationData
end
end MindFormal.A716RecallConsumers
