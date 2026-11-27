import MindTag
import MindFormal.Run.A641Awareness.CompleteProjection

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.CompleteProjected
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

variable [Finite J]

/-- Complete given native continuations, with each recipient's own pool,
all heterogeneous value kinds and moving original correlated loadings.
The actual stopped bracket and common enclosure are charged once, and
projection is performed on the original loadings before squaring. -/
@[clause "23.10" 32]
theorem result_23_10_32_L645
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none)
    {D : A → Type*} [∀ a, Fintype (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (allowance cap : (a : A) → Fin (N a) → D a → ℝ)
    (ha : ∀ a i d, 0 < allowance a i d) (hcap : ∀ a i d, 0 ≤ cap a i d)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hstop : ∀ ω ∈ enclosure, (H : WithTop ℝ≥0) ≤ τ ω)
    (hbracket : ∀ ω ∈ enclosure, ∀ a i d,
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (ProjectedHistory.rowFunctional i (b a d)) H τ ω ≤ ENNReal.ofReal (cap a i d)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ p : (a : A) × (Fin (N a) × D a),
        CountableScopeRepair.rowPrice (allowance p.1 p.2.1 p.2.2) (cap p.1 p.2.1 p.2.2)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a i (t : ℝ≥0), t ≤ H →
        ‖vector E a ω i (b a) t‖ ≤ doseRetention (loss E a ω i) t *
          ‖vector E a ω i (b a) 0‖ +
            forcingBill (loss E a ω i) (vectorForcing E a ω i (b a)) t +
              2 * Real.sqrt (∑ d, allowance a i d ^ 2) :=
  joint_bill E lower upper b H τ hτ allowance cap ha hcap enclosure hm he hstop hbracket

end
end MindFormal.A641Awareness.CompleteProjected
