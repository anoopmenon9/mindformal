import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.ReportMargins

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

/-- The source and reports are read from the complete actual OM1
continuation, including the missing-report symbols. Its declared full joint
TV certificate must pay acquisition, copying, query writers and all clocks.
No replacement by a terminal state-distance bound or a success-conditioned
law is made by this adapter. -/
theorem native_report_bill
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (C : BinaryReception) (ε : ℝ) (hε : 0 ≤ ε)
    (bound : Page.totalVariation (μ.map D.read) C.reportLaw ≤ ε) :
    |(μ.map D.read).real reportsAgree-(1-C.disagreement)| ≤ ε ∧
    (1-C.leftError)*(1-C.rightError)-ε ≤ (μ.map D.read).real reportsCorrect ∧
    (ε < 1/2 → ∀ i x, reportAt i x = some true →
      |posterior (μ.map D.read) (reportPartition i) reportsSource x-
        (1-(if i then C.rightError else C.leftError))| ≤ 2*ε/(1/2-ε) ∧
      |posterior (μ.map D.read) (reportPartition i) reportsOne x-(1-C.disagreement)| ≤
        2*ε/(1/2-ε)) ∧
    (ε < 1/2 → ∀ p, p ≤ C.threshold-2*ε/(1/2-ε) →
      reportsOne ⊆ commonBelief (everyoneBelieves (μ.map D.read) reportPartition p)
        reportsSource) ∧
    (ε < (1-C.disagreement)/2 → 0 < (μ.map D.read).real reportsOne) := by
  have agree := tv_event_error (μ.map D.read) C.reportLaw bound reportsAgree
    (Set.to_countable _).measurableSet
  have correct := tv_event_error (μ.map D.read) C.reportLaw bound reportsCorrect
    (Set.to_countable _).measurableSet
  have one := tv_event_error (μ.map D.read) C.reportLaw bound reportsOne
    (Set.to_countable _).measurableSet
  rw [(report_reference C).1] at agree
  rw [(report_reference C).2.1] at correct
  rw [(report_reference C).2.2] at one
  refine ⟨agree,by linarith [(abs_le.mp correct).1],?_,?_,?_⟩
  · intro small i x hx
    exact report_posterior_error C (μ.map D.read) ε hε small bound i x hx
  · intro small p margin
    exact (report_common_belief C (μ.map D.read) ε p hε small bound margin).2.2
  · intro small
    linarith [(abs_le.mp one).1]

end
end MindFormal.CompanionSharedEvidence
