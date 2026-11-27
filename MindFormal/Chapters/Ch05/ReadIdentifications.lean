import MindFormal.Chapters.Ch05.LearnedHolding
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.20 R3: uncropped finite-test recall, over ALL native action slots. -/
def nativeRecall (C : LearningRun Ω N n T Λ J 𝒩) (word : Fin N) (a b : ℝ) (z : Ω) : Prop :=
  ∃ k, (C.record k z).2 = .inl word ∧ (C.record k z).1 ∈ Icc a b

/-- 04.20 R3: the full native free-recall event, not just selected
slots. nativeRecallSlotCoverage is the exact missing protocol enumeration
identification, in addition to full omission/retention/reference margins.
It supplies an identity of finite reads, never a probability-order premise. -/
theorem live_04_20_full_read (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (baseline : ReportPlan C m) (practice : ReportPlan C r) (word : Fin N)
    (aB bB aP bP : ℝ)
    (fullOmissionRetentionRecallCalibration : baseline.Margins ∧ practice.Margins)
    (referenceRecallCoding : ∀ z, reported (baseline.label z) word ∧
      ¬reported (practice.label z) word)
    (nativeRecallSlotCoverage : ∀ z,
      (nativeRecall C word aB bB z ↔ reported (baseline.observed z) word) ∧
      (nativeRecall C word aP bP z ↔ reported (practice.observed z) word)) :
    1-2*C.control.failure ≤ C.data.μ.real {z | nativeRecall C word aB bB z}-
      C.data.μ.real {z | nativeRecall C word aP bP z} := by
  have hb : {z | nativeRecall C word aB bB z} =
      {z | reported (baseline.observed z) word} := by
    ext z; exact (nativeRecallSlotCoverage z).1
  have hp : {z | nativeRecall C word aP bP z} =
      {z | reported (practice.observed z) word} := by
    ext z; exact (nativeRecallSlotCoverage z).2
  rw [hb,hp]
  exact live_04_20 C baseline practice word fullOmissionRetentionRecallCalibration
    referenceRecallCoding

/-- 04.21 S2--S3: a finite native report counts as a renewed thought
only if, after every earlier same-word report in this phase, the continuing
activity went below the declared reset band before this report. Every native
slot permitted by the actual refractory cap is examined; repeated emissions
without an intervening thought reset do not count as renewals. -/
def nativeRenewedCount (C : LearningRun Ω N n T Λ J 𝒩) (word : Fin N)
    (phase reset : ℝ) (z : Ω) : ℝ :=
  ∑ k ∈ Finset.range (⌊(C.horizon : ℝ)/C.data.pause false⌋₊+1),
    if (C.record k z).2 = .inl word ∧ phase ≤ (C.record k z).1 ∧
      ∃ s ∈ Ico phase (C.record k z).1,
        C.coordinate z (.inr (.inl word)) s < reset ∧
        ∀ j < k, (C.record j z).2 = .inl word → phase ≤ (C.record j z).1 →
          (C.record j z).1 ≤ s
    then 1 else 0

/-- 04.21 S3 finite actual-renewal clause: reference floor counts
transfer to the actual reset-qualified native count. renewedThoughtReadIdentification
is the exact missing S2 protocol/reset-to-code identity on the continuing
state; it is separate from reference count arithmetic and native score
calibration. Merely assuming that each bell emission is a new thought would
not supply this identity. The scalar margin can also be the source's
suppression-period or distractor-moderator count margin for the named phases. -/
theorem live_04_21_renewed (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (P : ReportPlan C m) (Q : ReportPlan C r) (word : Fin N) (a b reset : ℝ)
    (f : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (g : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    {gap : ℝ} (renewalResetAndBetweenReturnCalibration : P.Margins ∧ Q.Margins)
    (renewedThoughtCoding : ∀ z ∈ C.good, gap ≤ P.predicted f z-Q.predicted g z)
    (renewedThoughtReadIdentification :
      nativeRenewedCount C word a reset = P.read f ∧
      nativeRenewedCount C word b reset = Q.read g) :
    1-C.control.failure ≤ C.data.μ.real {z |
      gap ≤ nativeRenewedCount C word a reset z-nativeRenewedCount C word b reset z} := by
  rw [renewedThoughtReadIdentification.1,renewedThoughtReadIdentification.2]
  exact reportPlan_read_gap_finite C P Q renewalResetAndBetweenReturnCalibration.1
    renewalResetAndBetweenReturnCalibration.2 f g renewedThoughtCoding

/-- 04.21 S4 separate actual-renewal mean: explicit integrability of
both actual reset-qualified native counts and an adverse refractory bound
give the source expectation gap. The named count/read identity and reference
cycle margins remain supplied; no renewal count is inferred from emissions alone. -/
theorem live_04_21_renewed_mean (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (P : ReportPlan C m) (Q : ReportPlan C r) (word : Fin N) (a b reset : ℝ)
    (f : Ω → (Fin m → Fin N ⊕ Unit) → ℝ) (g : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    {gap B : ℝ} (hg : 0 ≤ gap) (hB : 0 ≤ B)
    (renewalResetAndBetweenReturnCalibration : P.Margins ∧ Q.Margins)
    (renewedThoughtCoding : ∀ z ∈ C.good, gap ≤ P.predicted f z-Q.predicted g z)
    (renewedThoughtReadIdentification :
      nativeRenewedCount C word a reset = P.read f ∧
      nativeRenewedCount C word b reset = Q.read g)
    (refractoryBound : ∀ z, -B ≤
      nativeRenewedCount C word a reset z-nativeRenewedCount C word b reset z)
    (actualUI : Integrable (nativeRenewedCount C word a reset) C.data.μ)
    (otherUI : Integrable (nativeRenewedCount C word b reset) C.data.μ) :
    gap*(1-C.control.failure)-B*C.control.failure ≤
      (∫ z, nativeRenewedCount C word a reset z ∂C.data.μ)-
        (∫ z, nativeRenewedCount C word b reset z ∂C.data.μ) := by
  rw [renewedThoughtReadIdentification.1] at refractoryBound actualUI ⊢
  rw [renewedThoughtReadIdentification.2] at refractoryBound otherUI ⊢
  exact reportPlan_read_gap_mean C P Q renewalResetAndBetweenReturnCalibration.1
    renewalResetAndBetweenReturnCalibration.2 f g hg hB renewedThoughtCoding
    refractoryBound actualUI otherUI

/-- 04.23 F1: actual free recall or OLD response has its declared
reference probability within epsilon. acquisitionFalseRecallCalibration
names the missing acquisition, full-pool/retention and native report-margin
derivation; falseRecallSlotCoverage identifies the complete scored window.
This supplies F1 separately from the joint OLD/DID and rating statements. -/
theorem live_04_23_false_recall (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (P : ReportPlan C m) (lure : Fin N) (a b : ℝ)
    (acquisitionFalseRecallCalibration : P.Margins)
    (falseRecallSlotCoverage : ∀ z, nativeRecall C lure a b z ↔ reported (P.observed z) lure) :
    |C.data.μ.real {z | nativeRecall C lure a b z}-
      C.data.μ.real {z | reported (P.label z) lure}| ≤ C.control.failure := by
  have he : {z | nativeRecall C lure a b z} = {z | reported (P.observed z) lure} := by
    ext z; exact falseRecallSlotCoverage z
  rw [he]
  have h := reportPlan_event_probability C P acquisitionFalseRecallCalibration
    (fun _ v ↦ reported v lure)
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- 04.28 B6--B7: full-pool dominance protection gives an actual
correct native report by U with probability >=1-epsilon. The named
fullDominanceProtectionCalibration is the exact missing B6/B7 complete-II
upper bound, retention and all-rival read-margin step, separate from reversal. -/
theorem live_04_28_protected (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (correct : Fin N) {L U : ℝ}
    (fullDominanceProtectionCalibration : LearningWindowCalibration C k correct L U) :
    1-C.control.failure ≤ C.data.μ.real (C.act k correct L U) := by
  exact learningRun_window_probability C k correct fullDominanceProtectionCalibration.margins
    fullDominanceProtectionCalibration.release

/-- 05.14 (14.6)--(14.7) actual row-versus-whole MEAN order. The
finite label-agreement statement is live_05_14. Here actual/reference UI
for both reads is explicit. exchangeableReferenceMeans names the missing
matched guessing/exchangeability identification of BOTH reference means;
timelySelectionAndWholeReportCalibration supplies both native report margins.
The printed reference advantage must exceed 2N epsilon on this common run. -/
theorem live_05_14_order (C : LearningRun Ω N n T Λ J 𝒩) {r total : ℕ} (hr : 0 < r)
    (row : ReportPlan C r) (whole : ReportPlan C total)
    (rowTruth : Ω → Fin r → Fin N) (wholeTruth : Ω → Fin total → Fin N)
    (held guess first spacing deadline : ℝ)
    (timelySelectionAndWholeReportCalibration : row.Margins ∧ whole.Margins)
    (exchangeableReferenceMeans :
      (∫ z, row.predicted (rowRead total rowTruth) z ∂C.data.μ) =
        total*guess+(1-guess)*(held+(total-held)*
          (min r (periodicReportCount first spacing deadline) : ℝ)/r) ∧
      (∫ z, whole.predicted (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.data.μ) =
        total*guess+(1-guess)*held)
    (sourceMargin : 2*(total : ℝ)*C.control.failure <
      (1-guess)*(total-held)*(min r (periodicReportCount first spacing deadline) : ℝ)/r)
    (rowUI : Integrable (row.read (rowRead total rowTruth)) C.data.μ)
    (wholeUI : Integrable (whole.read (fun z v ↦ correctCount (wholeTruth z) v)) C.data.μ)
    (referenceRowUI : Integrable (row.predicted (rowRead total rowTruth)) C.data.μ)
    (referenceWholeUI :
      Integrable (whole.predicted (fun z v ↦ correctCount (wholeTruth z) v)) C.data.μ) :
    (∫ z, whole.read (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.data.μ) <
      (∫ z, row.read (rowRead total rowTruth) z ∂C.data.μ) := by
  have ha := (abs_le.mp (reportPlan_read_mean C row timelySelectionAndWholeReportCalibration.1
    (rowRead total rowTruth) (Nat.cast_nonneg _)
    (rowRead_bounds hr (Nat.cast_nonneg _) rowTruth) rowUI referenceRowUI)).1
  have hb := (abs_le.mp (reportPlan_read_mean C whole timelySelectionAndWholeReportCalibration.2
    (fun z v ↦ correctCount (wholeTruth z) v) (Nat.cast_nonneg _)
    (fun z v ↦ correctCount_bounds (wholeTruth z) v) wholeUI referenceWholeUI)).2
  rw [exchangeableReferenceMeans.1] at ha
  rw [exchangeableReferenceMeans.2] at hb
  have hg := partial_report_gap (total : ℝ) held r
    (min r (periodicReportCount first spacing deadline) : ℝ) guess
  linarith

/-- 05.25 (1),(5): full normalized target at the actual constructed
continuing state, input, learned links and its own native focus history. -/
def learningRunTarget (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    (t : HorizonTime (C.horizon : ℝ)) (z : Ω) : ℝ :=
  let D := (C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon
  D.scalarTarget D.coupledHistory i t

/-- 05.25, 05.26: a sufficient positive constant-noise specification:
every non-trace coordinate is a positive scalar multiple of one primitive
Brownian source. Trace rows retain the constructor's zero loading. Correlation
between coordinates is allowed; cancellation within a row is excluded. -/
def positiveRequiredNoise
    (C : LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J)) : Prop :=
  ∀ i : CoordinateIndex (Fin N) n T Λ,
    (∀ a l, i ≠ .inr (.inr (.inr (a,l)))) → ∃ sigma : ℝ, 0 < sigma ∧
      ∃ j : J, ∀ k, C.data.noise.matrix i k = if k = j then sigma else 0

/-- 05.25 positive-noise existence clause: the exact missing
completePositiveNoiseReferenceConstruction must produce primitive positive
loadings, zero incoming item rows, verified continuing reference/controls,
early and late strict reference margins, and the requested failure budget.
The ACTUAL early-cost/later-benefit experiment then exists by the proved
corridor. This conditional theorem does not claim the source's Taylor and
native parameter-family construction has been discharged. -/
theorem live_05_25_exists (i : Fin N) (early late budget : ℝ)
    (completePositiveNoiseReferenceConstruction :
      ∃ joint single :
        LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
        positiveRequiredNoise joint ∧ positiveRequiredNoise single ∧
        (∀ z j, mindRelation (joint.data.toPhysicalNoiseData.start z).val i j = 0 ∧
          mindRelation (single.data.toPhysicalNoiseData.start z).val i j = 0) ∧
        early ∈ Icc 0 (joint.horizon : ℝ) ∧ late ∈ Icc 0 (joint.horizon : ℝ) ∧
        early ∈ Icc 0 (single.horizon : ℝ) ∧ late ∈ Icc 0 (single.horizon : ℝ) ∧
        joint.control.failure+single.control.failure ≤ budget ∧
        ∀ z w,
          joint.refCoordinate z (.inr (.inl i)) early+
              joint.control.error+single.control.error <
            single.refCoordinate w (.inr (.inl i)) early ∧
          single.refCoordinate w (.inr (.inl i)) late+
              joint.control.error+single.control.error <
            joint.refCoordinate z (.inr (.inl i)) late) :
    ∃ joint single :
        LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
      positiveRequiredNoise joint ∧ positiveRequiredNoise single ∧
      (∀ z j, mindRelation (joint.data.toPhysicalNoiseData.start z).val i j = 0 ∧
        mindRelation (single.data.toPhysicalNoiseData.start z).val i j = 0) ∧
      1-budget ≤ (joint.data.μ.prod single.data.μ).real {z |
        joint.coordinate z.1 (.inr (.inl i)) early <
            single.coordinate z.2 (.inr (.inl i)) early ∧
        single.coordinate z.2 (.inr (.inl i)) late <
            joint.coordinate z.1 (.inr (.inl i)) late} := by
  obtain ⟨joint,single,hj,hs,hzero,heJ,hlJ,heS,hlS,hb,hm⟩ :=
    completePositiveNoiseReferenceConstruction
  refine ⟨joint,single,hj,hs,hzero,?_⟩
  have h := live_05_25_reversal joint single i heJ hlJ heS hlS hm
  linarith

/-- 05.26 HW18--HW20 existence gap: supplied construction must exhibit
primitive data, a VERIFIED full learning reference/control, zero initial
links, closed early/late windows and strict raised/lowered reference count
margins. From this named existential intermediate, a constructed ACTUAL
zero-link experiment gains count with the stated finite probability. The
invariant-face/acquisition construction itself remains unproved. -/
theorem live_05_26_helpful_exists (need a b c d : ℝ)
    (learnedInvariantReferenceConstruction :
      ∃ C : LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
      positiveRequiredNoise C ∧
      (∀ z i j, mindRelation (C.data.toPhysicalNoiseData.start z).val i j = 0) ∧
      Icc a b ⊆ Icc 0 (C.horizon : ℝ) ∧ Icc c d ⊆ Icc 0 (C.horizon : ℝ) ∧
      ∀ z ∈ C.good, learnedReferenceCount C (need-C.control.error) a b z <
        learnedReferenceCount C (need+C.control.error) c d z) :
    ∃ C : LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
      positiveRequiredNoise C ∧
      (∀ z i j, mindRelation (C.data.toPhysicalNoiseData.start z).val i j = 0) ∧
      1-C.control.failure ≤ C.data.μ.real {z |
        learnedHoldingCount C need a b z < learnedHoldingCount C need c d z} := by
  obtain ⟨C,hnoise,hzero,he,hl,hm⟩ := learnedInvariantReferenceConstruction
  exact ⟨C,hnoise,hzero,live_05_26_learned C he hl hm⟩

/-- 05.26 HW19--HW20 harmful existence gap is separately supplied:
zero initial links, verified full learning reference/control and strict
reference count LOSS margins. The resulting actual experiment loses count
with finite-horizon probability >=1-epsilon; this theorem does not fabricate
the damaging invariant-region construction from the helpful one's premises. -/
theorem live_05_26_harmful_exists (need a b c d : ℝ)
    (harmfulZeroLinkReferenceConstruction :
      ∃ C : LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
      positiveRequiredNoise C ∧
      (∀ z i j, mindRelation (C.data.toPhysicalNoiseData.start z).val i j = 0) ∧
      Icc a b ⊆ Icc 0 (C.horizon : ℝ) ∧ Icc c d ⊆ Icc 0 (C.horizon : ℝ) ∧
      ∀ z ∈ C.good, learnedReferenceCount C (need-C.control.error) c d z <
        learnedReferenceCount C (need+C.control.error) a b z) :
    ∃ C : LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J),
      positiveRequiredNoise C ∧
      (∀ z i j, mindRelation (C.data.toPhysicalNoiseData.start z).val i j = 0) ∧
      1-C.control.failure ≤ C.data.μ.real {z |
        learnedHoldingCount C need c d z < learnedHoldingCount C need a b z} := by
  obtain ⟨C,hnoise,hzero,he,hl,hm⟩ := harmfulZeroLinkReferenceConstruction
  exact ⟨C,hnoise,hzero,live_05_26_harm C he hl hm⟩

end
end MindFormal
