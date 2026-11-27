import MindFormal.Tools.A891RecordCoexistence.ConnectedSupport
import MindFormal.Run.CompanionSharedEvidence.ReportMargins
import MindFormal.Run.CompanionSharedEvidence.SharedChannel

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins CompanionSharedEvidence
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The complete finite instrument contract for arbitrary record alphabets
and finitely retained sample atoms, before any binary numerical comparison. -/
theorem actual_finite_instrument {X I : Type*} [MeasurableSpace X] [Finite X]
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := X) (I := I) E.observed) :
    (positiveInstrument D).retained = {x | (μ.map D.read) {x} ≠ 0} ∧
    (positiveInstrument D).read = D.read ∧
    Measurable (positiveInstrument D).read ∧
    (positiveInstrument D).commonInformation =
      ⨅ i, information ((positiveInstrument D).partitions i) ∧
    (∀ F : Set (positiveInstrument D).Record, ∀ x,
      x ∈ commonKnowledge (positiveInstrument D).partitions F ↔
        component (positiveInstrument D).partitions x ⊆ F) := by
  have h := native_common_evidence D
  exact ⟨rfl, rfl, h.1, h.2.1, h.2.2.2.1⟩

/-- A general actual OM1 channel. The report bound is on the full joint
source/record distribution, and support belongs to the actual reports.
No conditional factorization of those reports is assumed. -/
theorem actual_reports
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (C : BinaryReception) (ε : ℝ) (hε : 0 ≤ ε)
    (bound : Page.totalVariation (μ.map D.read) C.reportLaw ≤ ε)
    (connected : ConnectedSupport μ (fun ω ↦ (D.read ω).2.1)
      (fun ω ↦ (D.read ω).2.2)) :
    (|(μ.map D.read).real reportsAgree - (1 - C.disagreement)| ≤ ε ∧
      (1 - C.leftError) * (1 - C.rightError) - ε ≤
        (μ.map D.read).real reportsCorrect) ∧
    (∀ (L : Type*) (f g : Option Bool → L) (U : Ω → L),
      (fun ω ↦ f (D.read ω).2.1) =ᵐ[μ] U →
      (fun ω ↦ g (D.read ω).2.2) =ᵐ[μ] U →
      ∃ v, (∀ r, μ {ω | (D.read ω).2.1 = r} ≠ 0 → f r = v) ∧
        (∀ s, μ {ω | (D.read ω).2.2 = s} ≠ 0 → g s = v) ∧
        U =ᵐ[μ] fun _ ↦ v) ∧
    (ε < (1 - C.disagreement) / 2 → 0 < (μ.map D.read).real reportsOne) := by
  have bill := native_report_bill E D C ε hε bound
  exact ⟨⟨bill.1, bill.2.1⟩,
    fun L f g U hl hr ↦ connected_common_constant μ _ _ connected f g U hl hr,
    bill.2.2.2.2⟩

/-- The positive instrument discards exactly null atoms, independently of
the source label, copying success, or whether a report is missing. Its
complete native information and knowledge contracts are retained. -/
theorem actual_instrument
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed) :
    (positiveInstrument D).retained = {x | (μ.map D.read) {x} ≠ 0} ∧
    (positiveInstrument D).read = D.read ∧
    Measurable (positiveInstrument D).read ∧
    (positiveInstrument D).commonInformation =
      ⨅ i, information ((positiveInstrument D).partitions i) ∧
    (∀ F : Set (positiveInstrument D).Record, ∀ x,
      x ∈ commonKnowledge (positiveInstrument D).partitions F ↔
        component (positiveInstrument D).partitions x ⊆ F) := by
  have h := native_common_evidence D
  exact ⟨rfl, rfl, h.1, h.2.1, h.2.2.2.1⟩

/-- A full native mismatch bill is sufficient for the quantitative part.
The two error events may be dependent and include preparation, acquisition,
query writing, both races, causal returns, and absent reports. -/
theorem actual_reports_of_mismatches
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (received : Ω → BinaryReception.World) (hr : Measurable received)
    (C : BinaryReception) (channel : μ.map received = C.law)
    (source : ∀ ω, (D.read ω).1 = (received ω).1)
    (q₁ q₂ : ℝ) (nonnegative : 0 ≤ q₁ + q₂)
    (left : μ.real {ω | (D.read ω).2.1 ≠ some (received ω).2.1} ≤ q₁)
    (right : μ.real {ω | (D.read ω).2.2 ≠ some (received ω).2.2} ≤ q₂)
    (connected : ConnectedSupport μ (fun ω ↦ (D.read ω).2.1)
      (fun ω ↦ (D.read ω).2.2)) :
    (|(μ.map D.read).real reportsAgree - (1 - C.disagreement)| ≤ q₁ + q₂ ∧
      (1 - C.leftError) * (1 - C.rightError) - (q₁ + q₂) ≤
        (μ.map D.read).real reportsCorrect) ∧
    (∀ (L : Type*) (f g : Option Bool → L) (U : Ω → L),
      (fun ω ↦ f (D.read ω).2.1) =ᵐ[μ] U →
      (fun ω ↦ g (D.read ω).2.2) =ᵐ[μ] U →
      ∃ v, (∀ r, μ {ω | (D.read ω).2.1 = r} ≠ 0 → f r = v) ∧
        (∀ s, μ {ω | (D.read ω).2.2 = s} ≠ 0 → g s = v) ∧
        U =ᵐ[μ] fun _ ↦ v) ∧
    (q₁ + q₂ < (1 - C.disagreement) / 2 →
      0 < (μ.map D.read).real reportsOne) := by
  exact actual_reports E D C (q₁ + q₂) nonnegative
    (copier_joint_bill E D received hr C channel source q₁ q₂ left right) connected

end
end MindFormal.A891RecordCoexistence
