import MindFormal.Run.CompanionSharedEvidence.SharedChannel
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- CM5's acquired copier is used at exactly its printed finite-certificate
scope: constant gain, quiet focus and value-blind O=x on the named pair.
III and the actual native first-report races remain live. The complete
acquisition/query/race budgets add by coupling, without independence of
actual states. Missing reports are errors. The budget is not reused after
releasing these holds and does not imply exact common information.
Supplied proof steps: none. -/
@[clause "19.14" 7]
theorem result_19_14_7
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (H : ℝ≥0) (a b : A) (m₁ m₂ : ℝ)
    (corner₁ : CM5Corner E H a m₁) (corner₂ : CM5Corner E H b m₂)
    (received : Ω → BinaryReception.World) (hr : Measurable received)
    (C : BinaryReception) (channel : μ.map received = C.law)
    (source : ∀ ω, (D.read ω).1 = (received ω).1)
    (q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (left : μ.real {ω | (D.read ω).2.1 ≠ some (received ω).2.1} ≤ q₁)
    (right : μ.real {ω | (D.read ω).2.2 ≠ some (received ω).2.2} ≤ q₂) :
    CM5Corner E H a m₁ ∧ CM5Corner E H b m₂ ∧
    Page.totalVariation (μ.map D.read) C.reportLaw ≤ q₁+q₂ ∧
    |(μ.map D.read).real reportsAgree-(1-C.disagreement)| ≤ q₁+q₂ ∧
    (1-C.leftError)*(1-C.rightError)-(q₁+q₂) ≤ (μ.map D.read).real reportsCorrect := by
  have bill := copier_joint_bill E D received hr C channel source q₁ q₂ left right
  have native := native_report_bill E D C (q₁+q₂) (add_nonneg hq₁ hq₂) bill
  exact ⟨corner₁,corner₂,bill,native.1,native.2.1⟩

end
end MindFormal.CompanionSharedEvidence
