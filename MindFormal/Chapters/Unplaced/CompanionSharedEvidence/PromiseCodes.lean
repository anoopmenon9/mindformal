import MindFormal.Run.CompanionSharedEvidence.PromiseCodes
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal BigOperators

variable {Ω A J H D C : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [Fintype H] [Fintype D] [Fintype C] [DecidableEq H]

/-- MC2.4 for actual noisy moving history/test continuations: distinct
tested response families require at least N deterministic code values and
ceiling log₂ N fixed bits. History-independent code-conditional responses
factor the matrix and bound its rank by code cardinality. The robust square
certificate pays every native entry error and every approximate-code error
in N(εP+εcode), retaining all writers and both races in the tested law.
No acquisition of arbitrary N or sufficiency of a printed score is asserted.
Supplied proof steps: none. -/
@[clause "21.12" 5]
theorem result_21_12_5
    (E : H → D → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed)
    (square : H → H → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (squareTest : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (square h d).observed) :
    (∀ code : H → C, Function.Injective (responseMatrix E test) →
      CodeSufficient code (responseMatrix E test) → Fintype.card H ≤ Fintype.card C) ∧
    (∀ (bits : ℕ) (code : H → Fin bits → Bool),
      Function.Injective (responseMatrix E test) → CodeSufficient code (responseMatrix E test) →
      Fintype.card H ≤ 2^bits ∧ Nat.clog 2 (Fintype.card H) ≤ bits) ∧
    (∀ (encode : Matrix H C ℝ) (decode : Matrix C D ℝ),
      (∀ h d, responseMatrix E test h d = ∑ c, encode h c*decode c d) →
      responseMatrix E test = encode*decode ∧
        (responseMatrix E test).rank ≤ Fintype.card C) ∧
    (∀ (reference : Matrix H H ℝ) (encode : Matrix H C ℝ) (decode : Matrix C H ℝ)
      (γ εP εcode : ℝ), (∀ i j, 0 ≤ reference i j) → 0 ≤ εP → 0 ≤ εcode →
      (∀ i, γ ≤ reference i i-∑ j ∈ Finset.univ.erase i, reference i j) →
      (∀ i j, |responseMatrix square squareTest i j-reference i j| ≤ εP) →
      (∀ i j, |(encode*decode) i j-responseMatrix square squareTest i j| ≤ εcode) →
      (Fintype.card H : ℝ)*(εP+εcode) < γ →
      (encode*decode).rank = Fintype.card H ∧ Fintype.card H ≤ Fintype.card C) := by
  exact ⟨native_code_card E test,native_code_bits E test,native_code_rank E test,
    native_approximate_code_rank square squareTest⟩

end
end MindFormal.CompanionSharedEvidence
