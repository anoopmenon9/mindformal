import MindFormal.Run.ReportPlans
import MindFormal.Equations.LearningIllustrations
import MindFormal.Tools.Moments
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.20 R3, 04.28 B4: recall means at least one designated correct
word report among the protocol's native slots; repetition does not add success. -/
def reported {m : ℕ} (v : Fin m → Fin N ⊕ Unit) (i : Fin N) : Prop := ∃ q, v q = .inl i

/-- 04.20 R1--R4: constructed-run recall reduction. The named missing
fullOmissionRetentionRecallCalibration must turn the full-II loss, both
retention budgets and absolute wP<wF<wS<wB boundaries into the plan's
native reference margins. referenceRecallCoding identifies which reference
vectors contain the word at least once. These are supplied intermediate
steps, not a proved acquisition protocol or an assumed live probability. -/
theorem live_04_20 (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (baseline : ReportPlan C m) (practice : ReportPlan C r) (word : Fin N)
    (fullOmissionRetentionRecallCalibration : baseline.Margins ∧ practice.Margins)
    (referenceRecallCoding : ∀ z, reported (baseline.label z) word ∧
      ¬reported (practice.label z) word) :
    1-2*C.control.failure ≤ C.data.μ.real {z | reported (baseline.observed z) word}-
      C.data.μ.real {z | reported (practice.observed z) word} := by
  have hb := (reportPlan_event_probability C baseline
    fullOmissionRetentionRecallCalibration.1 (fun _ v ↦ reported v word)).1
  have hp := (reportPlan_event_probability C practice
    fullOmissionRetentionRecallCalibration.2 (fun _ v ↦ reported v word)).2
  have eb : {z | reported (baseline.label z) word} = univ :=
    Set.eq_univ_of_forall (fun z ↦ (referenceRecallCoding z).1)
  have ep : {z | reported (practice.label z) word} = ∅ := by
    ext z; simp [(referenceRecallCoding z).2]
  rw [eb,probReal_univ] at hb
  rw [ep,measureReal_empty] at hp
  linarith

/-- 04.21 S1--S3: renewed-thought report counts on the constructed run.
renewalResetAndBetweenReturnCalibration supplies the missing complete
between-return II writes, post-report reset, renewed entry and all native
release/rival margins. renewedThoughtCoding identifies the reference
protocol's completed-thought code with the source periodic lower/upper
counts. It is not proved here that a sequence of bell emissions is that code. -/
theorem live_04_21 (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (suppression : ReportPlan C m) (expression : ReportPlan C r)
    (ns : Ω → (Fin m → Fin N ⊕ Unit) → ℝ)
    (ne : Ω → (Fin r → Fin N ⊕ Unit) → ℝ) (ts ds te de H : ℝ)
    (renewalResetAndBetweenReturnCalibration : suppression.Margins ∧ expression.Margins)
    (renewedThoughtCoding : ∀ z ∈ C.good,
      (periodicReportCount ts ds H : ℝ) ≤ suppression.predicted ns z ∧
      expression.predicted ne z ≤ (periodicReportCount te de H : ℝ)) :
    1-C.control.failure ≤ C.data.μ.real {z |
      (periodicReportCount ts ds H : ℝ)-(periodicReportCount te de H : ℝ) ≤
        suppression.read ns z-expression.read ne z} := by
  apply reportPlan_read_gap_finite C suppression expression
    renewalResetAndBetweenReturnCalibration.1 renewalResetAndBetweenReturnCalibration.2
  intro z hz
  have h := renewedThoughtCoding z hz
  linarith [h.1,h.2]

/-- 04.22 T1: a reported AND subsequently confirmed state conditions
the actual partialInfo-information advantage. The source's partialInfo, comparison,
state and later recognition stages are predicates on one actual report
vector. partialConfirmationCalibration supplies the unproved full-pool
reference/native margins; referenceProtocol identifies its three codes.
The positive measurable conditioning event is explicit; no randomization
exclusion of unresolved trials is silently added. -/
theorem live_04_22 (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (P : ReportPlan C m)
    (confirmed partialInfo comparison : (Fin m → Fin N ⊕ Unit) → Prop)
    (partialConfirmationCalibration : P.Margins)
    (referenceProtocol : ∀ z, confirmed (P.label z) ∧ partialInfo (P.label z) ∧
      ¬comparison (P.label z))
    (hT : MeasurableSet {z | confirmed (P.observed z)})
    (positive : 0 < C.data.μ.real {z | confirmed (P.observed z)}) :
    (1-2*C.control.failure)/C.data.μ.real {z | confirmed (P.observed z)} ≤
      (cond C.data.μ {z | confirmed (P.observed z)}).real {z | partialInfo (P.observed z)}-
      (cond C.data.μ {z | confirmed (P.observed z)}).real {z | comparison (P.observed z)} := by
  have hp := (reportPlan_event_probability C P partialConfirmationCalibration
    (fun _ v ↦ confirmed v ∧ partialInfo v)).1
  have hc := (reportPlan_event_probability C P partialConfirmationCalibration
    (fun _ v ↦ confirmed v ∧ comparison v)).2
  have ep : {z | confirmed (P.label z) ∧ partialInfo (P.label z)} = univ :=
    Set.eq_univ_of_forall (fun z ↦ ⟨(referenceProtocol z).1,(referenceProtocol z).2.1⟩)
  have ec : {z | confirmed (P.label z) ∧ comparison (P.label z)} = ∅ := by
    ext z; simp [(referenceProtocol z).2.2]
  rw [ep,probReal_univ] at hp
  rw [ec,measureReal_empty] at hc
  rw [live_cond_real C.data.μ _ _ hT,live_cond_real C.data.μ _ _ hT,← sub_div]
  apply div_le_div_of_nonneg_right _ positive.le
  change 1-2*C.control.failure ≤
    C.data.μ.real {z | confirmed (P.observed z) ∧ partialInfo (P.observed z)}-
      C.data.μ.real {z | confirmed (P.observed z) ∧ comparison (P.observed z)}
  linarith

/-- 04.22 T2--T4: the second live clause is recurrence of the reported
state after long rather than short unresolved attempts. Its distinct named
attemptFeedbackRetentionCalibration supplies complete omission loss,
feedback mismatch, retention and the later absolute whole/state boundaries.
The reference codes state recurrence, not the randomized trial inclusion rule. -/
theorem live_04_22_recurrence (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (long short : ReportPlan C m) (state : Fin N)
    (attemptFeedbackRetentionCalibration : long.Margins ∧ short.Margins)
    (referenceRecurrence : ∀ z, reported (long.label z) state ∧
      ¬reported (short.label z) state) :
    1-2*C.control.failure ≤ C.data.μ.real {z | reported (long.observed z) state}-
      C.data.μ.real {z | reported (short.observed z) state} := by
  exact live_04_20 C long short state attemptFeedbackRetentionCalibration referenceRecurrence

/-- 04.23 F4: two consecutive actual OLD/DID slots have a joint
criterion-CDF sandwich. criterionLaw supplies the measurable preparation's
joint rectangle masses (no independence). sourceAndImageryReportCalibration
is the missing acquisition, dose/retention and source-aware two-stage score
derivation. referenceRectangles identifies its lower/upper criterion regions.
The native reports and their probability sandwich are proved from these inputs. -/
theorem live_04_23 (C : LearningRun Ω N n T Λ J 𝒩) (P : ReportPlan C 2)
    (old did : Fin N) (_consecutive : P.slot 1 = P.slot 0+1)
    (ΘO ΘD : Ω → ℝ) (zOlo zDlo zOhi zDhi Flo Fhi : ℝ)
    (criterionLaw : Measurable ΘO ∧ Measurable ΘD ∧
      C.data.μ.real {z | ΘO z ≤ zOlo ∧ ΘD z ≤ zDlo} = Flo ∧
      C.data.μ.real {z | ΘO z ≤ zOhi ∧ ΘD z ≤ zDhi} = Fhi)
    (sourceAndImageryReportCalibration : P.Margins)
    (referenceRectangles : ∀ z ∈ C.good,
      ((ΘO z ≤ zOlo ∧ ΘD z ≤ zDlo) → P.label z 0 = .inl old ∧ P.label z 1 = .inl did) ∧
      ((P.label z 0 = .inl old ∧ P.label z 1 = .inl did) → ΘO z ≤ zOhi ∧ ΘD z ≤ zDhi)) :
    Flo-C.control.failure ≤
      C.data.μ.real {z | P.observed z 0 = .inl old ∧ P.observed z 1 = .inl did} ∧
    C.data.μ.real {z | P.observed z 0 = .inl old ∧ P.observed z 1 = .inl did} ≤
      Fhi+C.control.failure := by
  rw [← criterionLaw.2.2.1,← criterionLaw.2.2.2]
  apply criterion_probability_sandwich C.data.μ C.good _ _ _ (learningRun_good_spec C).2.2
  · intro z hz
    change P.observed z 0 = _ ∧ P.observed z 1 = _
    rw [reportPlan_plan_agreement C P sourceAndImageryReportCalibration z hz.1]
    exact (referenceRectangles z hz.1).1 hz.2
  · intro z hz
    apply (referenceRectangles z hz.1).2
    simpa [reportPlan_plan_agreement C P sourceAndImageryReportCalibration z hz.1] using hz.2

/-- 04.23 F5 mean clause: actual four-read inflation coding has the
reference mean within its bounded-scale error. Actual and reference
integrability are explicit, independent assumptions; the value-to-bin
calibration remains the named missing III/report step of this row. -/
theorem live_04_23_rating_mean (C : LearningRun Ω N n T Λ J 𝒩) (P : ReportPlan C 4)
    (rating : Ω → (Fin 4 → Fin N ⊕ Unit) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (imageryValueBinCalibration : P.Margins) (scale : ∀ z v, rating z v ∈ Icc 0 B)
    (actualUI : Integrable (P.read rating) C.data.μ)
    (referenceUI : Integrable (P.predicted rating) C.data.μ) :
    |(∫ z, P.read rating z ∂C.data.μ)-(∫ z, P.predicted rating z ∂C.data.μ)| ≤
      B*C.control.failure := by
  exact reportPlan_read_mean C P imageryValueBinCalibration rating hB scale actualUI referenceUI

end
end MindFormal
