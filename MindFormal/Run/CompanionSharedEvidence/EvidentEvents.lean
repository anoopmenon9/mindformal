import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.EvidentEvents

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J X I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ A N n V Λ J} [MeasurableSpace X]

/-- Posteriors use the actual complete-record law, restricted only by positivity
of atoms. Error reports and acquisition failures have not been conditioned away. -/
def nativePosterior (D : FiniteInstrument (X := X) (I := I) r) (i : I)
    (event : Set (positiveInstrument D).Record) (x : (positiveInstrument D).Record) : ℝ :=
  posterior (μ.map D.read) (D.partition i) (Subtype.val '' event) x.val

def nativeBelieves (D : FiniteInstrument (X := X) (I := I) r) (p : ℝ)
    (event : Set (positiveInstrument D).Record) : Set (positiveInstrument D).Record :=
  {x | ∀ i, p ≤ nativePosterior D i event x}

theorem nativeBelieves_mono (D : FiniteInstrument (X := X) (I := I) r) (p : ℝ) :
    Monotone (nativeBelieves D p) := by
  intro E F h x hx i
  exact (hx i).trans (posterior_mono _ _ (image_mono h) _)

/-- The native common-prior finite test. A numerical native belief read is a
separate calibrated interface; its equality is used to identify the very same
operator, rather than inferred from successful copying. -/
theorem native_evident_test [Finite X]
    (D : FiniteInstrument (X := X) (I := I) r) (p : ℝ)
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
        evidenceIter (nativeBelieves D p) event n := by
  refine ⟨?_, finite_evident_test _ (nativeBelieves_mono D p) event⟩
  funext F
  ext x
  simp only [calibrated, nativeBelieves, mem_ofPred_eq]

end
end MindFormal.CompanionSharedEvidence
