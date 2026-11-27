import MindTag
import MindFormal.Run.A640Standards.Encounter
import MindFormal.Run.A640Standards.QuotientStationary

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld NativeRows Matrix
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq

variable {Ω A J X I R : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))

/-- The solved finite entries and full joint sufficiency are precisely
the printed conditional hold. The invariant probability and entering law
are outputs. Every finite field query uses the same constructed mark law.
Aperiodicity is a separate requirement for convergence, as in the source. -/
@[clause "19.22" 45]
theorem result_19_22_45_L641
    (q : SolvedQuotient (I := I) (R := R) (p.kernel E))
    (next_retained : q.next = p.retain)
    (v : I → ℝ) (hv : ∑ i, v i = 1)
    (simple : ∀ z, q.matrix *ᵥ z = z → ∃ c, z = fun _ ↦ c) :
    (p.kernel E ∘ₘ q.entering v hv simple).map (fun r ↦ q.cell (p.retain r)) =
      (q.invariant v hv simple).toMeasure ∧
    IsUnit (QuotientMatrix.repair q.matrix v) ∧
    (∀ i, 0 ≤ QuotientMatrix.stationary q.matrix v i) ∧
    (∑ i, QuotientMatrix.stationary q.matrix v i=1) ∧
    QuotientMatrix.stationary q.matrix v ᵥ* q.matrix=QuotientMatrix.stationary q.matrix v ∧
    (∀ z : I → ℝ, (∑ i, z i=1) → z ᵥ* q.matrix=z →
      z=QuotientMatrix.stationary q.matrix v) ∧
    ∀ (ok : R → Bool) (query : R → Bool) (answer : Bool),
      (NativeRows.law (p.kernel E) (q.entering v hv simple) q.read q.read_measurable).price
        ok query answer =
      (∑ i, QuotientMatrix.stationary q.matrix v i*
        q.row (fun r ↦ ok r && decide (query r=answer)) i)/
      (∑ i, QuotientMatrix.stationary q.matrix v i*q.row ok i) := by
  have h := QuotientMatrix.stationary_formula q.matrix v q.matrix_stochastic hv simple
  refine ⟨?_, QuotientMatrix.repair_isUnit q.matrix v q.matrix_stochastic hv simple,
    h.1,h.2.1,h.2.2.1,h.2.2.2,fun ok query answer ↦ q.price v hv simple ok query answer⟩
  rw [← next_retained]
  exact q.next_cell v hv simple

/-- The exact finite free denominator is also the actual native accepted
mass. Positive free mass is required before the query prices normalize. -/
@[clause "19.22" 45]
theorem result_free_19_22_45_L641
    (q : SolvedQuotient (I := I) (R := R) (p.kernel E))
    (v : I → ℝ) (hv : ∑ i, v i = 1)
    (simple : ∀ z, q.matrix *ᵥ z = z → ∃ c, z = fun _ ↦ c)
    (ok : R → Bool)
    (positive : 0 < ∑ i, QuotientMatrix.stationary q.matrix v i * q.row ok i)
    {D : Type*} [Fintype D] (query : R → D) :
    let M := NativeRows.law (p.kernel E) (q.entering v hv simple)
      q.read q.read_measurable
    0 < M.accepted ok ∧ (∀ d, 0 ≤ M.price ok query d) ∧
      (∑ d, M.price ok query d) = 1 := by
  let M := NativeRows.law (p.kernel E) (q.entering v hv simple)
    q.read q.read_measurable
  have he : M.accepted ok =
      ∑ i, QuotientMatrix.stationary q.matrix v i * q.row ok i :=
    (NativeRows.accepted_integral _ _ _ q.read_measurable ok).trans
      (q.integral_row v hv simple ok)
  have hp : 0 < M.accepted ok := by rw [he]; exact positive
  exact ⟨hp, M.accepted_price_normalized ok query hp⟩

end
end MindFormal.A640Standards
