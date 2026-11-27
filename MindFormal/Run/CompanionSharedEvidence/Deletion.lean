import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.Deletion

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

/-- The survivor's complete record contains the retained bit and every
allowed probe, but its missing bit is still conditionally fair. The joint
law is the actual native complete-record pushforward, not an abstract fair
bit substituted after deletion. -/
theorem native_surviving_xor_lower
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := R × Bool) (I := Unit) E.observed)
    (record : CompanionSocial.BitRecord R) (actual : record.jointLaw = μ.map D.read)
    (fair : ∀ᵐ r ∂record.recordLaw, record.posterior r = 1/2)
    (kept : R → Bool) (hk : Measurable kept) (estimate : R → ℝ) (he : Measurable estimate) :
    (1/4 : ℝ≥0∞) ≤
      ∫⁻ z, ENNReal.ofReal ((estimate z.1-
        if Bool.xor (kept z.1) z.2 then (1 : ℝ) else 0)^2) ∂μ.map D.read := by
  have lower := surviving_xor_lower record fair kept hk estimate he
  rwa [xorSquareRisk,actual] at lower

theorem native_paired_square_bound
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := Bool × Bool) (I := Unit) E.observed)
    (ε : ℝ) (completeError : (μ.map D.read) {z | z.1 ≠ z.2} ≤ ENNReal.ofReal ε) :
    pairedSquareRisk (μ.map D.read) ≤ ENNReal.ofReal ε := by
  rwa [paired_square_eq_error]

end
end MindFormal.CompanionSharedEvidence
