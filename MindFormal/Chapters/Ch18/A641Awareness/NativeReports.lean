import MindTag
import MindFormal.Chapters.Ch18.A641Awareness.NativeMessages
import MindFormal.Tools.A641Awareness.DiskProjection

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal RealInnerProductSpace

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Fintype J] in
/-- C: (2.8) on the declared successful native report/decoder certificate.
The reports and recipient output are scored from the actual full record,
including paths, primary receipts, clocks and marks. The two premises are
exactly the independently certified report and acquired decoder errors;
the inverse here is a mathematical comparison, not an extra native
operation. All implementation failure is on the same common event S. -/
@[clause "19.30" 12]
theorem result_19_30_12_L645 {Mark : Type*}
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (reportRead outputRead : OfferRecord A N n V Λ Mark → Plane)
    (Z : Ω → Plane) (p q : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1) (hsep : |⟪p,q⟫| < 1)
    (S : Set Ω) (εrep εdec πrun : ℝ) (hS : MeasurableSet S)
    (hprob : 1-πrun ≤ μ.real S)
    (hZ : ∀ ω ∈ S,‖Z ω‖ ≤ 2)
    (hrep : ∀ ω ∈ S,‖reportRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)-twoReports p q (Z ω)‖ ≤ εrep)
    (hdec : ∀ ω ∈ S,‖outputRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)-
      diskProjection ((reportsEquiv p q hp hq hsep).symm
        (reportRead (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)))‖ ≤ εdec) :
    MeasurableSet S ∧ 1-πrun ≤ μ.real S ∧ ∀ ω ∈ S,
      ‖outputRead (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)-Z ω‖ ≤
        εrep/Real.sqrt (1-|⟪p,q⟫|)+εdec :=
  ⟨hS,hprob,fun ω hω ↦ decoded_report_error p q (Z ω) _ _ hp hq hsep
    (hZ ω hω) (hrep ω hω) (hdec ω hω)⟩

end
end MindFormal.A641Awareness
