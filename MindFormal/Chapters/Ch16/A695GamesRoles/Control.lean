import MindTag
import MindFormal.Run.A695GamesRoles.Control

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A678NativeRoles
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.17.6, MY1.6's matched fixed-response control, L697. Both arms
score actual native primary deliveries with the same linear coefficients,
including all preparation returns/costs. The displayed payoff-table
calibrations and identical training totals are the printed matched holds.
Only the control freezes the conditional free reply at its entering p0.
The derived net difference has no partner-learning term: an initially
losing act stays losing. This does not substitute fixed demand for a
learning rival in the main phenomenon. -/
@[clause "19.17" 6]
theorem result_19_17_6_L697
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (p p' : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
    (S : PrimaryReturn A N n V Λ) : FixedResponseLaw E E' p p' S :=
  fixed_response_law E E' p p' S

end
end MindFormal.A695GamesRoles
