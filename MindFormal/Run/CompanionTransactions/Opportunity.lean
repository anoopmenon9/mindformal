import MindFormal.Run.CompanionTransactions.MarketInterface
import MindFormal.Equations.CompanionTransactions.Focus

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)

/-- Every opportunity is an actual complete native continuation of one
fixed member. This retains D11's original sensed/primary ports, all physical
arrays, both clocks, the causal world and the original Brownian sources. -/
def FixedContinuation (member : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J) :=
  {E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB //
    E.observed.member = member}

/-- The declared protocol family selects permitted implementations,
not arbitrary new pulse sizes, durations or input ports. -/
def Opportunity {member : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    (allowed : Set (FixedContinuation hB member)) := {E // E ∈ allowed}

end
end MindFormal.CompanionTransactions
