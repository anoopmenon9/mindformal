import MindFormal.Run.CompanionSharedEvidence.EvidentEvents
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
  [MeasurableSpace X] [Finite X]

/-- OM3.1 on the complete native channel's positive atoms, under its declared
common prior and separately checked calibration. The finite descending
sequence stabilizes at exactly common p-belief, and yields both evidency and
support of the asserted event. Truth is not inserted into the belief operator.
The record contains failures as well as successful reports; no writer is held.
Supplied proof steps: none. -/
@[clause "19.14" 3]
theorem result_19_14_3
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := X) (I := I) E.observed) (p : ℝ)
    (event : Set (positiveInstrument D).Record)
    (beliefRead : I → Set (positiveInstrument D).Record → (positiveInstrument D).Record → ℝ)
    (calibrated : ∀ i F x, beliefRead i F x = nativePosterior D i F x) :
    (fun F ↦ {x | ∀ i, p ≤ beliefRead i F x}) = nativeBelieves D p ∧
    ∃ n ≤ (nativeBelieves D p event).ncard,
      commonBelief (nativeBelieves D p) event = evidenceIter (nativeBelieves D p) event n ∧
      evidenceIter (nativeBelieves D p) event n ⊆
        nativeBelieves D p (evidenceIter (nativeBelieves D p) event n) ∧
      evidenceIter (nativeBelieves D p) event n ⊆ nativeBelieves D p event ∧
      ∀ m, n ≤ m → evidenceIter (nativeBelieves D p) event m =
        evidenceIter (nativeBelieves D p) event n :=
  native_evident_test D p event beliefRead calibrated

end
end MindFormal.CompanionSharedEvidence
