import MindFormal.Run.CompanionSharedEvidence.ContractDecoding
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J C R L : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {X : R → Type*} [∀ r, MeasurableSpace (X r)]
  [Finite C] [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L]

/-- MC2.3 on the actual complete conditional learning/signing laws. Each
role may have its own arbitrary measurable record space. A zero-error
measurable compliance decoder exists for every required role exactly when
the label is constant on overlap components of the finite contingencies.
It is a statistical record theorem, with no frozen writer and no claim that
the available contents or native action race execute that decoder. The
equal-prior approximate binary optimum is attained and pays the actual
record-law TV; it is not a breach probability. Supplied proof steps: none. -/
@[clause "21.12" 3]
theorem result_21_12_3
    (E : R → C → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : ∀ r c, FiniteInstrument (X := X r) (I := Unit) (E r c).observed)
    (label : C → L) :
    ((∀ r, ∃ d : X r → L, Decodes (contractLaws E D r) label d) ↔
      ∀ c c', Relation.EqvGen (RoleOverlap (contractLaws E D)) c c' → label c = label c') ∧
    (∀ r c c',
      Page.binaryRisk (contractLaws E D r c) (contractLaws E D r c')
        (Page.densityDecision (contractLaws E D r c) (contractLaws E D r c')) =
          (1-Page.totalVariation (contractLaws E D r c) (contractLaws E D r c'))/2 ∧
      ∀ S : Set (X r), MeasurableSet S →
        (1-Page.totalVariation (contractLaws E D r c) (contractLaws E D r c'))/2 ≤
          Page.binaryRisk (contractLaws E D r c) (contractLaws E D r c') S) := by
  refine ⟨native_component_decoder E D label,?_⟩
  intro r c c'
  dsimp only [contractLaws]
  exact Page.binary_optimum _ _

end
end MindFormal.CompanionSharedEvidence
