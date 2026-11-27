import MindFormal.Run.A695GamesRoles.ValueReads
import MindFormal.Tools.A695GamesRoles.Welfare

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J Allocation : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The complete actual native linear read of each allocation. All priced
consequences must be included in its declared coefficients/domain. -/
def allocationRead (ell : (a : A) → Allocation → Fin (N a) × Fin (n a) × V a → ℝ)
    (t : ℝ≥0) (ω : Ω) (a : A) (z : Allocation) : ℝ :=
  ∑ p, ell a z p * mindValue (E.observed.path a t ω) p.1 p.2.1 p.2.2

omit [Finite J] in
/-- The endpoint standard is the actual endpoint native read. Its
whole-domain certificate is supplied as printed, not inferred from consent
or an accepted-price distribution. Each person's allowance stays in their
own declared units, even if rankings reverse. -/
theorem native_endpoint_efficiency
    (ell : (a : A) → Allocation → Fin (N a) × Fin (n a) × V a → ℝ)
    (domain : Set Allocation) (candidate : Allocation) (H : ℝ≥0) (ω : Ω)
    (error : A → ℝ)
    (efficient : ¬ ∃ y ∈ domain,
      (∀ a, allocationRead E ell H ω a candidate ≤ allocationRead E ell H ω a y) ∧
        ∃ a, allocationRead E ell H ω a candidate < allocationRead E ell H ω a y)
    (uniform : ∀ y ∈ domain, ∀ a,
      allocationRead E ell 0 ω a y - allocationRead E ell 0 ω a candidate - error a ≤
        allocationRead E ell H ω a y - allocationRead E ell H ω a candidate) :
    ¬ ∃ y ∈ domain,
      (∀ a, error a ≤ allocationRead E ell 0 ω a y - allocationRead E ell 0 ω a candidate) ∧
        ∃ a, error a < allocationRead E ell 0 ω a y - allocationRead E ell 0 ω a candidate :=
  endpoint_efficiency_allowance domain candidate (allocationRead E ell 0 ω)
    (allocationRead E ell H ω) error efficient uniform

end
end MindFormal.A695GamesRoles
