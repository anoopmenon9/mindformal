import MindTag
import MindFormal.Example.A695GamesRoles.CueWithoutMeaning

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : RaceCoord → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
include hnull in
/-- Construct a complete admitted three-content, two-value-kind native
mind on the supplied original Brownian ground hB. The initial sigma field
contains null sets so the native continuation and its regulator can be
constructed. At the declared preparation the cue is aware while both
represented meaning carriers are strictly below the same awareness bar,
almost surely. The constructed run has only the ordinary activity floor;
no desired awareness outcome or complete experiment is a premise. This is
an existence witness at its preparation time, not a persistence assertion. -/
@[clause "23.7" 39]
theorem result_23_7_39_L697 :
    ∃ E : CompleteExperiment (A := Unit) (N := fun _ ↦ 3) (n := fun _ ↦ 2)
        (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB,
      CountableContinuationRepair.OrdinaryFloor E () ∧
      (∀ᵐ ω ∂μ,
        (E.observed.member ()).reads.awarenessBar ≤
          mindActivity (E.observed.path () 0 ω) 0 ∧
        ∀ i ∈ ({1,2} : Finset (Fin 3)),
          mindActivity (E.observed.path () 0 ω) i <
            (E.observed.member ()).reads.awarenessBar) :=
  cue_without_meaning_witness hB hnull

end
end MindFormal.A695GamesRoles
