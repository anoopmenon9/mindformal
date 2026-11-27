import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.ContractDecoding
import MindFormal.Tools.BinaryInformation

set_option linter.style.header false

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

/-- Conditional learning-and-signing laws are the pushforwards of the
specified complete experiments. An unsuccessful or missing record is kept
by the instrument; the law is never conditioned on execution succeeding. -/
def contractLaws
    (E : R → C → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : ∀ r c, FiniteInstrument (X := X r) (I := Unit) (E r c).observed) :
    (r : R) → C → Measure (X r) := fun r c ↦ μ.map (D r c).read

theorem native_component_decoder [Finite C] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Nonempty L]
    (E : R → C → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : ∀ r c, FiniteInstrument (X := X r) (I := Unit) (E r c).observed)
    (label : C → L) :
    (∀ r, ∃ d : X r → L, Decodes (contractLaws E D r) label d) ↔
      ∀ c c', Relation.EqvGen (RoleOverlap (contractLaws E D)) c c' →
        label c = label c' :=
  role_component_decoder_iff (contractLaws E D) label

end
end MindFormal.CompanionSharedEvidence
