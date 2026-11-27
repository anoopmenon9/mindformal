/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.TimeShiftWindow
import MindFormal.Run.A716RecallConsumers.TimeExtendWindow
import MindFormal.Run.A716RecallConsumers.TimeShiftNormal
import MindFormal.Run.A716RecallConsumers.TimeShiftWorld

/-! Deterministic entry of the same complete native experiment. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open ObservedContinuation.EquationWindow
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def elapsedEquations (s : ℝ≥0) : (elapsedObserved E.observed s).NativeEquations
    (elapsed_brownian hB s) where
  window k := elapsedWindow (extendedWindow (E.equations.window k)
    (show (k : ℝ≥0) ≤ s + k from le_add_self)) le_rfl
  coverage := by
    filter_upwards [E.equations.coverage] with ω h T
    obtain ⟨k, hk⟩ := h (s + T)
    refine ⟨k, le_min ?_ ?_⟩
    · exact (le_add_self : T ≤ s + T).trans (hk.trans ((E.equations.window k).time_le ω))
    · exact (le_tsub_iff_right (le_self_add.trans hk)).2 (by simpa only [add_comm] using hk)

def elapsedExperiment (s : ℝ≥0) : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (elapsed_brownian hB s) where
  observed := elapsedObserved E.observed s
  admitted a := by rw [elapsedObserved_member]; exact E.admitted a
  equations := elapsedEquations E s
  normal := elapsedNormal E.normal s
  receipts := elapsedReceipts E.observed E.receipts s

theorem elapsedExperiment_path (s t : ℝ≥0) (a : A) (ω : Ω) :
    (elapsedExperiment E s).observed.path a t ω = E.observed.path a (s + t) ω :=
  elapsedObserved_path E.observed s t a ω

end
end MindFormal.A716RecallConsumers
