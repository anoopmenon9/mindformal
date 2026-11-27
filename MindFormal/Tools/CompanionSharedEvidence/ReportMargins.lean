import MindFormal.Tools.CompanionSharedEvidence.BinaryChannel
import MindFormal.Tools.BinaryInformation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set ProbabilityTheory
attribute [local instance] Classical.propDecidable

abbrev ReportWorld := Bool × Option Bool × Option Bool
instance : MeasurableSpace (Option Bool) := ⊤
instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩
instance : MeasurableSpace ReportWorld := ⊤
instance : MeasurableSingletonClass ReportWorld := ⟨fun _ ↦ trivial⟩
def completeReport (x : BinaryReception.World) : ReportWorld :=
  (x.1,some x.2.1,some x.2.2)
def reportAt (i : Bool) (x : ReportWorld) : Option Bool := if i then x.2.2 else x.2.1
def reportPartition (i : Bool) : Setoid ReportWorld := Setoid.ker (reportAt i)
def reportsOne : Set ReportWorld := {x | x.2.1 = some true ∧ x.2.2 = some true}
def reportsSource : Set ReportWorld := {x | x.1 = true}
def reportsAgree : Set ReportWorld := {x | ∃ b : Bool, x.2.1 = some b ∧ x.2.2 = some b}
def reportsCorrect : Set ReportWorld := {x | x.2.1 = some x.1 ∧ x.2.2 = some x.1}
def BinaryReception.reportLaw (C : BinaryReception) : Measure ReportWorld :=
  C.law.map completeReport
instance (C : BinaryReception) : IsProbabilityMeasure C.reportLaw := inferInstanceAs
  (IsProbabilityMeasure (C.law.map completeReport))

theorem report_reference_event (C : BinaryReception) (S : Set ReportWorld) :
    C.reportLaw.real S = C.law.real (completeReport ⁻¹' S) := by
  rw [BinaryReception.reportLaw,Measure.real,Measure.map_apply
    (measurable_of_countable completeReport) (Set.to_countable S).measurableSet]
  rfl

theorem report_reference (C : BinaryReception) :
    C.reportLaw.real reportsAgree = 1-C.disagreement ∧
    C.reportLaw.real reportsCorrect = (1-C.leftError)*(1-C.rightError) ∧
    C.reportLaw.real reportsOne = (1-C.disagreement)/2 := by
  have ha : completeReport ⁻¹' reportsAgree = {x | x.2.1 = x.2.2} := by
    ext x; simp [completeReport,reportsAgree]; aesop
  have hc : completeReport ⁻¹' reportsCorrect = {x | x.2.1 = x.1 ∧ x.2.2 = x.1} := by
    ext x; simp [completeReport,reportsCorrect]
  have ho : completeReport ⁻¹' reportsOne = BinaryReception.allOne := by
    ext x; simp [completeReport,reportsOne,BinaryReception.allOne]
  rw [report_reference_event,report_reference_event,report_reference_event,ha,hc,ho]
  exact ⟨C.report_table.2.2.2.2.1,C.report_table.2.2.2.2.2,C.report_table.2.1⟩

theorem report_reference_posterior (C : BinaryReception) (i : Bool) (x : ReportWorld)
    (one : reportAt i x = some true) :
    C.reportLaw.real {y | reportAt i x = reportAt i y} = 1/2 ∧
    posterior C.reportLaw (reportPartition i) reportsSource x =
      1-(if i then C.rightError else C.leftError) ∧
    posterior C.reportLaw (reportPartition i) reportsOne x = 1-C.disagreement := by
  have cell : completeReport ⁻¹' {y | reportAt i x = reportAt i y} =
      {y | BinaryReception.report i y = true} := by
    rw [one]
    ext ⟨z,a,b⟩; cases i <;> cases a <;> cases b <;>
      simp [completeReport,reportAt,BinaryReception.report]
  have marginal : C.reportLaw.real {y | reportAt i x = reportAt i y} = 1/2 := by
    rw [report_reference_event,cell]; exact C.report_marginal i true
  refine ⟨marginal,?_,?_⟩
  · unfold posterior
    change C.reportLaw.real (reportsSource ∩ {y | reportAt i x = reportAt i y}) /
      C.reportLaw.real {y | reportAt i x = reportAt i y} = _
    rw [marginal,report_reference_event]
    have pre : completeReport ⁻¹' (reportsSource ∩ {y | reportAt i x = reportAt i y}) =
        BinaryReception.sourceOne ∩ {y | BinaryReception.report i (true,true,true) =
          BinaryReception.report i y} := by
      rw [one]
      ext ⟨z,a,b⟩; cases i <;> cases a <;> cases b <;>
        simp [completeReport,reportAt,reportsSource,
          BinaryReception.sourceOne,BinaryReception.report]
    rw [pre]
    rw [C.real_event]
    cases i <;> simp [BinaryReception.sourceOne,BinaryReception.report,
      BinaryReception.weight,BinaryReception.reception,Fintype.sum_prod_type] <;> ring
  · unfold posterior
    change C.reportLaw.real (reportsOne ∩ {y | reportAt i x = reportAt i y}) /
      C.reportLaw.real {y | reportAt i x = reportAt i y} = _
    rw [marginal,report_reference_event]
    have pre : completeReport ⁻¹' (reportsOne ∩ {y | reportAt i x = reportAt i y}) =
        BinaryReception.allOne := by
      rw [one]
      ext ⟨z,a,b⟩; cases i <;> cases a <;> cases b <;>
        simp [completeReport,reportAt,reportsOne,BinaryReception.allOne]
    rw [pre]
    change C.law.real {x | x.2.1 = true ∧ x.2.2 = true}/(1/2) = _
    rw [C.report_table.2.1]
    ring

theorem tv_event_error {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (bound : Page.totalVariation P Q ≤ ε) (S : Set X) (hS : MeasurableSet S) :
    |P.real S-Q.real S| ≤ ε :=
  ((Page.totalVariation_attained P Q).2 S hS).trans bound

theorem ratio_error (a b p ε : ℝ) (hε : 0 ≤ ε) (small : ε < 1/2)
    (hp : 0 ≤ p ∧ p ≤ 1) (num : |a-p*(1/2)| ≤ ε) (den : |b-1/2| ≤ ε) :
    0 < b ∧ |a/b-p| ≤ 2*ε/(1/2-ε) := by
  have low : 1/2-ε ≤ b := by linarith [(abs_le.mp den).1]
  have hb : 0 < b := by linarith
  have error : |a-p*b| ≤ 2*ε := by
    calc
      |a-p*b| = |(a-p*(1/2))+p*(1/2-b)| := by congr 1; ring
      _ ≤ |a-p*(1/2)|+|p*(1/2-b)| := abs_add_le _ _
      _ ≤ ε+ε := add_le_add num (by
        rw [abs_mul,abs_of_nonneg hp.1,abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left den hp.1).trans (by nlinarith))
      _ = 2*ε := by ring
  refine ⟨hb,?_⟩
  have eq : a/b-p = (a-p*b)/b := by field_simp
  rw [eq,abs_div,abs_of_pos hb]
  exact (div_le_div_of_nonneg_right error hb.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) low)

/-- Complete joint report TV pays failures and missing reports. The
posterior price is derived by controlling both joint numerator and report
marginal, without conditioning the native law on successful copying. -/
theorem report_posterior_error (C : BinaryReception) (P : Measure ReportWorld)
    [IsProbabilityMeasure P] (ε : ℝ) (hε : 0 ≤ ε) (small : ε < 1/2)
    (bound : Page.totalVariation P C.reportLaw ≤ ε) (i : Bool) (x : ReportWorld)
    (one : reportAt i x = some true) :
    |posterior P (reportPartition i) reportsSource x-
      (1-(if i then C.rightError else C.leftError))| ≤ 2*ε/(1/2-ε) ∧
    |posterior P (reportPartition i) reportsOne x-(1-C.disagreement)| ≤
      2*ε/(1/2-ε) := by
  obtain ⟨marginal,source,allone⟩ := report_reference_posterior C i x one
  have den := tv_event_error P C.reportLaw bound {y | reportAt i x = reportAt i y}
    (Set.to_countable _).measurableSet
  rw [marginal] at den
  have general (E : Set ReportWorld) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
      (post : posterior C.reportLaw (reportPartition i) E x = p) :
      |posterior P (reportPartition i) E x-p| ≤ 2*ε/(1/2-ε) := by
    have num := tv_event_error P C.reportLaw bound
      (E ∩ {y | reportAt i x = reportAt i y}) (Set.to_countable _).measurableSet
    have reference : C.reportLaw.real (E ∩ {y | reportAt i x = reportAt i y}) = p*(1/2) := by
      unfold posterior at post
      change C.reportLaw.real (E ∩ {y | reportAt i x = reportAt i y}) /
        C.reportLaw.real {y | reportAt i x = reportAt i y} = p at post
      rw [marginal] at post
      linarith
    rw [reference] at num
    exact (ratio_error _ _ p ε hε small hp num den).2
  constructor
  · apply general reportsSource _ _ source
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> linarith [C.left_nonneg,C.left_small,C.right_nonneg,C.right_small]
  · apply general reportsOne _ _ allone
    have hd0 : 0 ≤ C.disagreement := by
      have he := C.report_table.2.2.1
      have hn : 0 ≤ C.law.real {x | x.2.1 = false ∧ x.2.2 = true} := measureReal_nonneg
      linarith
    have hd1 : C.disagreement ≤ 1 := by
      have ht := C.threshold_gt_half
      have hl : C.threshold ≤ 1-C.disagreement := min_le_right _ _
      linarith
    exact ⟨by linarith,by linarith⟩

theorem report_common_belief (C : BinaryReception) (P : Measure ReportWorld)
    [IsProbabilityMeasure P] (ε p : ℝ) (hε : 0 ≤ ε) (small : ε < 1/2)
    (bound : Page.totalVariation P C.reportLaw ≤ ε)
    (margin : p ≤ C.threshold-2*ε/(1/2-ε)) :
    reportsOne ⊆ everyoneBelieves P reportPartition p reportsOne ∧
    reportsOne ⊆ everyoneBelieves P reportPartition p reportsSource ∧
    reportsOne ⊆ commonBelief (everyoneBelieves P reportPartition p) reportsSource := by
  have evid : reportsOne ⊆ everyoneBelieves P reportPartition p reportsOne := by
    intro x hx i
    have hi : reportAt i x = some true := by cases i <;> first | exact hx.1 | exact hx.2
    have he := (report_posterior_error C P ε hε small bound i x hi).2
    have ht : C.threshold ≤ 1-C.disagreement := min_le_right _ _
    linarith [(abs_le.mp he).1]
  have supp : reportsOne ⊆ everyoneBelieves P reportPartition p reportsSource := by
    intro x hx i
    have hi : reportAt i x = some true := by cases i <;> first | exact hx.1 | exact hx.2
    have he := (report_posterior_error C P ε hε small bound i x hi).1
    have ht : C.threshold ≤ 1-(if i then C.rightError else C.leftError) := by
      cases i
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
    linarith [(abs_le.mp he).1]
  exact ⟨evid,supp,fun _ hx ↦ ⟨reportsOne,hx,evid,supp⟩⟩

theorem report_calibration_price (C : BinaryReception) (P : Measure ReportWorld)
    [IsProbabilityMeasure P] (ε δ p : ℝ) (hε : 0 ≤ ε) (small : ε < 1/2)
    (bound : Page.totalVariation P C.reportLaw ≤ ε)
    (confidence : Bool → Set ReportWorld → ReportWorld → ℝ)
    (calibrated : ∀ i F x, |confidence i F x-posterior P (reportPartition i) F x| ≤ δ)
    (margin : p ≤ C.threshold-2*ε/(1/2-ε)-δ) :
    reportsOne ⊆ commonBelief (fun F ↦ {x | ∀ i, p ≤ confidence i F x}) reportsSource := by
  obtain ⟨evid,supp,_⟩ := report_common_belief C P ε (p+δ) hε small bound (by linarith)
  intro x hx
  refine ⟨reportsOne,hx,?_,?_⟩
  · intro y hy i
    have hi := evid hy i
    have error := (abs_le.mp (calibrated i reportsOne y)).1
    linarith
  · intro y hy i
    have hi := supp hy i
    have error := (abs_le.mp (calibrated i reportsSource y)).1
    linarith

end
end MindFormal.CompanionSharedEvidence
