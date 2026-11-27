/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.PreparedProbe
import MindFormal.Run.A716RecallConsumers.Loading

/-! The probe's reference target is the full literal entering pool. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {star : MindState (Fin (N a)) (n a) (V a) (Λ a)} {δ : ℝ}

namespace ProbeControls
variable (C : ProbeControls E a H star δ)

theorem ofEntry_target (entry : Set Ω) (hm : MeasurableSet entry) (ε : ℝ)
    (hμ : 1 - ε ≤ μ.real entry)
    (he : ∀ ω ∈ entry, ‖memoryState E a 0 ω - star ∘ memoryIndex‖ ≤ δ)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0) (i : Fin (N a)) :
    (C.ofEntry entry hm ε hμ he).refTarget i =
      normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift C.drive 0 star) i := by
  exact (C.coefficients.fullTarget_eq C.drive star hψ i).symm

end ProbeControls
end
end MindFormal.A716RecallConsumers
