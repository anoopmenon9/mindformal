/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.CompanionBounds.Quiet
import MindTag

/-! A native existential separation of awareness from focus and action.
The complete experiment is constructed from the admitted quiet-read primitives. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- 11.1.5: one admitted continuing native mind with original positive
activity noise crosses its raw-awareness bar arbitrarily late while every
actual slot of both native clocks is empty, with all output ports enabled.
No quiet run, successful event, or completed experiment is supplied. -/
@[clause "11.1" 5]
theorem result_11_1_5 {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : PageReductions.Flat.Coord 1 → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    InstanceAdmission Quiet.mind ∧
    ∃ E : CompleteExperiment (A := Unit) (N := fun _ ↦ 1) (n := fun _ ↦ 1)
        (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB,
      E.observed.member () = Quiet.mind ∧
      (∀ H ω c k, (E.observed.records H ω () c).val.val k = emptyActionSlot (Fin 1)) ∧
      ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0,
        s ≤ t ∧ 1 < GivenCompleteHistory.activity E.observed () t ω 0 :=
  ⟨Quiet.admitted, Quiet.experiment hB hnull, rfl,
    Quiet.records_empty hB hnull, Quiet.awareness hB hnull⟩

end
end MindFormal.CompanionBounds
