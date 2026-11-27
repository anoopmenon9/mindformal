import MindFormal.Run.CompanionSharedEvidence.SharedChannel
import MindFormal.Tools.CompanionSharedEvidence.HighAccuracy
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

/-- The actual complete finite channel can coordinate on its shared source
with the certified OM3.2 error while full private report support forces every
completed common variable to be constant. Positivity is checked from the
declared actual conditional channel, never inferred from coordinate noise.
Missing-report vertices are included. All native writers and both races
remain in D, and the quantitative premise is a full joint report bill.
Supplied proof steps: none. -/
@[clause "19.14" 1]
theorem result_19_14_1
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (C : BinaryReception) (ε : ℝ) (hε : 0 ≤ ε)
    (bound : Page.totalVariation (μ.map D.read) C.reportLaw ≤ ε)
    (channel : CompanionSocial.ConditionalPrivateChannel μ (fun ω ↦ (D.read ω).1)
      (fun ω ↦ (D.read ω).2.1) (fun ω ↦ (D.read ω).2.2))
    (leftPositive : ∀ r, ∀ᵐ z ∂μ.map (fun ω ↦ (D.read ω).1),
      channel.leftProbability z r ≠ 0)
    (rightPositive : ∀ r, ∀ᵐ z ∂μ.map (fun ω ↦ (D.read ω).1),
      channel.rightProbability z r ≠ 0) :
    |(μ.map D.read).real reportsAgree-(1-C.disagreement)| ≤ ε ∧
    (1-C.leftError)*(1-C.rightError)-ε ≤ (μ.map D.read).real reportsCorrect ∧
    (∀ (L : Type*) (f g : Option Bool → L) (U : Ω → L),
      (fun ω ↦ f (D.read ω).2.1) =ᵐ[μ] U →
      (fun ω ↦ g (D.read ω).2.2) =ᵐ[μ] U →
      ∃ v, (∀ r, f r = v) ∧ (∀ s, g s = v) ∧ U =ᵐ[μ] fun _ ↦ v) := by
  obtain ⟨ha,hc,_⟩ := native_report_bill E D C ε hε bound
  refine ⟨ha,hc,?_⟩
  intro L f g U hl hr
  exact CompanionSocial.full_support_common_constant μ _ _
    (CompanionSocial.conditional_full_support μ _ _ _ channel leftPositive rightPositive)
    f g U hl hr

/-- Arbitrarily accurate agreement and arbitrarily high calibrated common
belief coexist with trivial exact common information. On the very same law
the numerical confidence read zero is uncalibrated. Copying accuracy alone
therefore supplies neither an exact common-knowledge assertion nor native
posterior calibration. This is the explicitly declared finite comparison;
native use additionally pays its complete report bill. Supplied steps: none. -/
@[clause "19.14" 4]
theorem result_19_14_4 (tolerance : ℝ) (positive : 0 < tolerance) :
    ∃ C : BinaryReception,
      0 < C.disagreement ∧ 1-tolerance < C.law.real {x | x.2.1 = x.2.2} ∧
      1-tolerance < C.threshold ∧
      (∀ a b : Bool, CompanionSocial.supportPair C.law (fun x ↦ x.2.1)
        (fun x ↦ x.2.2) a b) ∧
      (∀ (L : Type*) (f g : Bool → L) (U : BinaryReception.World → L),
        (fun x ↦ f x.2.1) =ᵐ[C.law] U → (fun x ↦ g x.2.2) =ᵐ[C.law] U →
        ∃ v, (∀ a, f a = v) ∧ (∀ b, g b = v) ∧ U =ᵐ[C.law] fun _ ↦ v) ∧
      posterior C.law (BinaryReception.partition false) BinaryReception.sourceOne
        (true,true,true) ≠ 0 :=
  high_accuracy_trivial_common tolerance positive

/-- OM3.2's explicit fair-source independent reception law: all four report
masses, agreement and both-correct probabilities, the source and all-one
posteriors, first-order test, evidency condition, and attained maximum
common-belief degree. These posteriors are calculations under the declared
law; a native confidence read requires its separate calibration.
Supplied proof steps: none. -/
@[clause "19.14" 5]
theorem result_19_14_5 (C : BinaryReception) :
    (C.law.real {x | x.2.1 = false ∧ x.2.2 = false} = (1-C.disagreement)/2 ∧
    C.law.real {x | x.2.1 = true ∧ x.2.2 = true} = (1-C.disagreement)/2 ∧
    C.law.real {x | x.2.1 = false ∧ x.2.2 = true} = C.disagreement/2 ∧
    C.law.real {x | x.2.1 = true ∧ x.2.2 = false} = C.disagreement/2 ∧
    C.law.real {x | x.2.1 = x.2.2} = 1-C.disagreement ∧
    C.law.real {x | x.2.1 = x.1 ∧ x.2.2 = x.1} =
      (1-C.leftError)*(1-C.rightError)) ∧
    (∀ i x, BinaryReception.report i x = true →
      posterior C.law (BinaryReception.partition i) BinaryReception.sourceOne x =
        1-(if i then C.rightError else C.leftError) ∧
      posterior C.law (BinaryReception.partition i) BinaryReception.allOne x =
        1-C.disagreement) ∧
    (∀ p, max C.leftError C.rightError < p →
      p ≤ min (1-C.leftError) (1-C.rightError) →
      everyoneBelieves C.law BinaryReception.partition p BinaryReception.sourceOne =
        BinaryReception.allOne) ∧
    (∀ p, BinaryReception.allOne ⊆ everyoneBelieves C.law BinaryReception.partition p
      BinaryReception.allOne ↔ p ≤ 1-C.disagreement) ∧
    (1/2 < C.threshold) ∧
    (∀ p x, x ∈ BinaryReception.allOne →
      (x ∈ commonBelief (everyoneBelieves C.law BinaryReception.partition p)
        BinaryReception.sourceOne ↔ p ≤ C.threshold)) := by
  refine ⟨C.report_table,?_,C.first_order,C.allOne_evident,C.threshold_gt_half,
    C.common_threshold⟩
  intro i x hx
  exact ⟨by rw [C.posterior_source,hx]; rfl,C.posterior_allOne i x hx⟩

/-- OM3.2--3 on the actual full moving report law including missing reports.
The quantitative TV premise pays acquisition and every native query write.
Both numerator and denominator produce the conservative posterior price;
positive all-one mass requires its additional strict margin. Numerical
native confidence pays its own calibration error as well. None of these
bounds is a native support/connectivity or exact-knowledge theorem.
Supplied proof steps: none. -/
@[clause "19.14" 6]
theorem result_19_14_6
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
    (ε < (1-C.disagreement)/2 → 0 < (μ.map D.read).real reportsOne) ∧
    (ε < 1/2 → ∀ (δ p : ℝ)
      (confidence : Bool → Set ReportWorld → ReportWorld → ℝ),
      (∀ i F x, |confidence i F x-posterior (μ.map D.read) (reportPartition i) F x| ≤ δ) →
      p ≤ C.threshold-2*ε/(1/2-ε)-δ →
      reportsOne ⊆ commonBelief (fun F ↦ {x | ∀ i, p ≤ confidence i F x}) reportsSource) := by
  obtain ⟨agree,correct,post,belief,positive⟩ := native_report_bill E D C ε hε bound
  exact ⟨agree,correct,post,belief,positive,
    fun small δ p confidence calibrated margin ↦
      report_calibration_price C (μ.map D.read) ε δ p hε small bound confidence calibrated margin⟩

end
end MindFormal.CompanionSharedEvidence
