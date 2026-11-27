/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftRows
import MindFormal.Run.A699Shared.CutWorld

/-! The actual continuation at deterministic probe entry. Native clocks
are computed from strict preparatory records by the installed cut. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ ℱ' : Filtration ℝ≥0 mΩ}

theorem elapsed_cut_filtration (s : ℝ≥0) :
    cutFiltration (isStoppingTime_const ℱ s) = elapsedFiltration ℱ s := by
  apply Filtration.ext
  funext t
  change (cut_add_stopping (isStoppingTime_const ℱ s) t).measurableSpace = ℱ (s + t)
  exact IsStoppingTime.measurableSpace_const ℱ (s + t)

def observedTransport (he : ℱ = ℱ') (r : ObservedContinuation μ ℱ A N n V Λ J) :
    ObservedContinuation μ ℱ' A N n V Λ J := he ▸ r

theorem observedTransport_member (he : ℱ = ℱ')
    (r : ObservedContinuation μ ℱ A N n V Λ J) :
    (observedTransport he r).member = r.member := by cases he; rfl

theorem observedTransport_path (he : ℱ = ℱ')
    (r : ObservedContinuation μ ℱ A N n V Λ J) :
    (observedTransport he r).path = r.path := by cases he; rfl

theorem observedTransport_push (he : ℱ = ℱ')
    (r : ObservedContinuation μ ℱ A N n V Λ J) :
    (observedTransport he r).push = r.push := by cases he; rfl

theorem observedTransport_input (he : ℱ = ℱ')
    (r : ObservedContinuation μ ℱ A N n V Λ J) :
    (observedTransport he r).input = r.input := by cases he; rfl

theorem observedTransport_mode (he : ℱ = ℱ')
    (r : ObservedContinuation μ ℱ A N n V Λ J) :
    (observedTransport he r).rawMode = r.rawMode := by cases he; rfl

def elapsedObserved (r : ObservedContinuation μ ℱ A N n V Λ J) (s : ℝ≥0) :
    ObservedContinuation μ (elapsedFiltration ℱ s) A N n V Λ J :=
  observedTransport (elapsed_cut_filtration s) (cutObserved r (isStoppingTime_const ℱ s))

theorem elapsedObserved_member (r : ObservedContinuation μ ℱ A N n V Λ J) (s : ℝ≥0) :
    (elapsedObserved r s).member = r.member :=
  observedTransport_member _ _

theorem elapsedObserved_path (r : ObservedContinuation μ ℱ A N n V Λ J)
    (s t : ℝ≥0) (a : A) (ω : Ω) :
    (elapsedObserved r s).path a t ω = r.path a (s + t) ω := by
  unfold elapsedObserved
  rw [observedTransport_path]
  rfl

theorem elapsedObserved_push (r : ObservedContinuation μ ℱ A N n V Λ J)
    (s t : ℝ≥0) (a : A) (ω : Ω) :
    (elapsedObserved r s).push a t ω = r.push a (s + t) ω - r.push a s ω := by
  unfold elapsedObserved
  rw [observedTransport_push]
  rfl

theorem elapsedObserved_input (r : ObservedContinuation μ ℱ A N n V Λ J)
    (s t : ℝ≥0) (ω : Ω) :
    (elapsedObserved r s).input t ω = r.input (s + t) ω := by
  unfold elapsedObserved
  rw [observedTransport_input]
  rfl

theorem elapsedObserved_mode (r : ObservedContinuation μ ℱ A N n V Λ J)
    (s t : ℝ≥0) (ω : Ω) :
    (elapsedObserved r s).rawMode t ω = r.rawMode (s + t) ω := by
  unfold elapsedObserved
  rw [observedTransport_mode, cut_rawMode]

end
end MindFormal.A716RecallConsumers
