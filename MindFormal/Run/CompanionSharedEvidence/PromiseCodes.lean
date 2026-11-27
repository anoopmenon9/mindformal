import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.PromiseCodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal BigOperators

variable {Ω A J H D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The tested response includes all realized outcomes of its native
continuation. The caller declares the conditional history and test family;
no public score is presumed to be sufficient for this family. -/
def responseMatrix
    (E : H → D → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed) :
    Matrix H D ℝ := fun h d ↦ (μ.map (test h d).read).real {true}

theorem native_code_card {C : Type*} [Fintype H] [Fintype C]
    (E : H → D → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed)
    (code : H → C) (different : Function.Injective (responseMatrix E test))
    (sufficient : CodeSufficient code (responseMatrix E test)) :
    Fintype.card H ≤ Fintype.card C :=
  deterministic_code_card code (responseMatrix E test) different sufficient

theorem native_code_bits [Fintype H]
    (E : H → D → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed)
    (bits : ℕ) (code : H → Fin bits → Bool)
    (different : Function.Injective (responseMatrix E test))
    (sufficient : CodeSufficient code (responseMatrix E test)) :
    Fintype.card H ≤ 2^bits ∧ Nat.clog 2 (Fintype.card H) ≤ bits :=
  deterministic_code_bits bits code (responseMatrix E test) different sufficient

theorem native_code_rank {C : Type*} [Finite H] [Fintype C] [Fintype D]
    (E : H → D → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed)
    (encode : Matrix H C ℝ) (decode : Matrix C D ℝ)
    (conditional : ∀ h d, responseMatrix E test h d = ∑ c, encode h c*decode c d) :
    responseMatrix E test = encode*decode ∧
      (responseMatrix E test).rank ≤ Fintype.card C :=
  randomized_code_rank (responseMatrix E test) encode decode conditional

theorem native_approximate_code_rank {C : Type*} [Fintype H] [Fintype C] [DecidableEq H]
    (E : H → H → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (test : ∀ h d, FiniteInstrument (X := Bool) (I := Unit) (E h d).observed)
    (reference : Matrix H H ℝ) (encode : Matrix H C ℝ) (decode : Matrix C H ℝ)
    (γ εP εcode : ℝ) (nonnegative : ∀ i j, 0 ≤ reference i j)
    (hP : 0 ≤ εP) (hcode : 0 ≤ εcode)
    (gap : ∀ i, γ ≤ reference i i-∑ j ∈ Finset.univ.erase i, reference i j)
    (nativeError : ∀ i j, |responseMatrix E test i j-reference i j| ≤ εP)
    (codeError : ∀ i j, |(encode*decode) i j-responseMatrix E test i j| ≤ εcode)
    (margin : (Fintype.card H : ℝ)*(εP+εcode) < γ) :
    (encode*decode).rank = Fintype.card H ∧ Fintype.card H ≤ Fintype.card C :=
  approximate_code_rank reference (responseMatrix E test) encode decode γ εP εcode
    nonnegative hP hcode gap nativeError codeError margin

end
end MindFormal.CompanionSharedEvidence
