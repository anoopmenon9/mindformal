import MindFormal.Run.CompanionSharedEvidence.Deletion
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal ENNReal

variable {Ω A J R : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [MeasurableSpace R]

/-- MC2.6's independent-bit corner and its moving execution price.
Deletion weakly enlarges the intersection of fixed information sets, but
every measurable survivor-only real XOR forecast still pays 1/4 when the
missing bit stays fair conditional on the ENTIRE retained record, including
all allowed probes. Both laws are complete native-record laws and the
paired target is the same XOR. An implemented paired binary output pays
its whole-run error as squared error, so error below 1/4 gives strict loss
on deletion. Its supplied complete error must include copying, computation
and return races; no new XOR acquisition or universal independence is claimed.
Supplied proof steps: none. -/
@[clause "21.12" 8]
theorem result_21_12_8
    (survivor pair : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (surviving : FiniteInstrument (X := R × Bool) (I := Unit) survivor.observed)
    (paired : FiniteInstrument (X := Bool × Bool) (I := Unit) pair.observed)
    (record : CompanionSocial.BitRecord R) (actual : record.jointLaw = μ.map surviving.read)
    (fair : ∀ᵐ r ∂record.recordLaw, record.posterior r = 1/2)
    (kept : R → Bool) (hk : Measurable kept)
    (sameTarget : ∀ ω, (paired.read ω).2 =
      Bool.xor (kept (surviving.read ω).1) (surviving.read ω).2)
    (εpair : ℝ)
    (completeError : (μ.map paired.read) {z | z.1 ≠ z.2} ≤ ENNReal.ofReal εpair) :
    (∀ (I X : Type*) (information : I → Set X) (removed : I),
      (⋂ i, information i) ⊆ ⋂ i, ⋂ (_ : i ≠ removed), information i) ∧
    (∀ ω, (paired.read ω).2 = Bool.xor (kept (surviving.read ω).1) (surviving.read ω).2) ∧
    pairedSquareRisk (μ.map paired.read) ≤ ENNReal.ofReal εpair ∧
    (∀ estimate : R → ℝ, Measurable estimate →
      (1/4 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal ((estimate z.1-
        if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0)^2) ∂μ.map surviving.read) ∧
    (εpair < 1/4 → ∀ estimate : R → ℝ, Measurable estimate →
      pairedSquareRisk (μ.map paired.read) <
        ∫⁻ z, ENNReal.ofReal ((estimate z.1-
          if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0)^2) ∂μ.map surviving.read) := by
  have upper := native_paired_square_bound pair paired εpair completeError
  have lower := native_surviving_xor_lower survivor surviving record actual fair kept hk
  refine ⟨fun _ _ ↦ deletion_information,sameTarget,upper,lower,?_⟩
  intro margin estimate measurable
  have price : ENNReal.ofReal εpair < (1/4 : ℝ≥0∞) := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1/4)).mpr margin
    simpa using h
  exact (upper.trans_lt price).trans_le (lower estimate measurable)

end
end MindFormal.CompanionSharedEvidence
