import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J X I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  [MeasurableSpace X] [Finite X]

/-- On the finite instrument of the actual complete moving continuation,
discard exactly its zero-mass atoms. The common information algebra is the
intersection of private record algebras, its atoms are the support components,
and common knowledge holds exactly on components contained in the event.
Iterated knowledge terminates within the event's finite cardinality. Both
native races, world returns and all learning remain inside the encoded record;
no positive support or independent-noise claim is inferred from C2.
Supplied proof steps: none. -/
@[clause "19.14" 2]
theorem result_19_14_2
    (D : FiniteInstrument (X := X) (I := I) E.observed) :
    let P := positiveInstrument D
    Measurable P.read ∧
    P.commonInformation = ⨅ i, information (P.partitions i) ∧
    (∀ event : Set P.Record,
      (InformationAtom P.commonInformation event ↔ ∃ x, event = component P.partitions x)) ∧
    (∀ event : Set P.Record, ∀ x,
      x ∈ commonKnowledge P.partitions event ↔ component P.partitions x ⊆ event) ∧
    (∀ event : Set P.Record, ∃ k ≤ event.ncard,
      commonKnowledge P.partitions event = knowledge P.partitions event k ∧
      ∀ m, k ≤ m → knowledge P.partitions event m = knowledge P.partitions event k) :=
  native_common_evidence D

end
end MindFormal.CompanionSharedEvidence
