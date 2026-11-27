import MindFormal.Run.A630NativeMargins.Records

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J X I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ A N n V Λ J} [MeasurableSpace X]

/-- OM3 uses precisely the positive atoms of the declared complete-record
pushforward. No atom is selected according to successful copying or reporting. -/
def positiveInstrument (D : FiniteInstrument (X := X) (I := I) r) :
    FiniteInstrument (X := X) (I := I) r :=
  { D with
    retained := {x | (μ.map D.read) {x} ≠ 0}
    retains_positive := by intro x hx; exact hx }

/-- The actual record channel, common algebra, atoms and common knowledge,
including the finite termination certificate. This export has no gain, focus,
value or action hold. -/
theorem native_common_evidence [Finite X]
    (D : FiniteInstrument (X := X) (I := I) r) :
    let P := positiveInstrument D
    Measurable P.read ∧
    P.commonInformation = ⨅ i, information (P.partitions i) ∧
    (∀ E : Set P.Record,
      (InformationAtom P.commonInformation E ↔ ∃ x, E = component P.partitions x)) ∧
    (∀ E : Set P.Record, ∀ x,
      x ∈ commonKnowledge P.partitions E ↔ component P.partitions x ⊆ E) ∧
    (∀ E : Set P.Record, ∃ k ≤ E.ncard,
      commonKnowledge P.partitions E = knowledge P.partitions E k ∧
      ∀ m, k ≤ m → knowledge P.partitions E m = knowledge P.partitions E k) := by
  dsimp only
  exact ⟨(positiveInstrument D).measurable_read,
    (positiveInstrument D).common_intersection,
    (positiveInstrument D).atoms, (positiveInstrument D).common_knowledge,
    finite_commonKnowledge (positiveInstrument D).partitions⟩

end
end MindFormal.CompanionSharedEvidence
