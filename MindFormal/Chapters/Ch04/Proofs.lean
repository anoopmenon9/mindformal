import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch04.Deliberation
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Equations.Growth
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The general forms of chapter 4's statements, each for any case of noise meeting the
interface; `Chapters/Ch04` applies each at constant noise. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is
`result_04_24_reference_equal_rates`. -/
theorem result_04_24_reference_equal_rates_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {μ₂ γ₁ γ₂ : ℝ}
    (hμ₂ : 0 < μ₂)
    (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) :
    0 < growthRate (experiment.data.data.activity.ν) μ₂ γ₁ γ₂ ↔ (experiment.data.data.activity.ν)
      * μ₂ < γ₁ * γ₂ := by
  exact growthRate_pos_iff (μ₁ := experiment.data.data.activity.ν) (μ₂ := μ₂) (γ₁ := γ₁) (γ₂ :=
    γ₂) (hμ₁ := experiment.data.data.activity.ν_pos) (hμ₂ := hμ₂) (hγ₁ := hγ₁) (hγ₂ := hγ₂)

/-- For any case of noise. At the constant case this theorem is
`result_04_26_reference`. -/
theorem result_04_26_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (b : Fin n)
    (a : T)
    (C₀ v₀ : ℝ)
    (C E : ℝ → ℝ)
    (t dC : ℝ)
    (hC : HasDerivAt C dC t)
    (hE : HasDerivAt E ((C t) ^ 2) t) :
    HasDerivAt (wearValue (experiment.data.data.η b) (experiment.data.data.τ a) C₀ v₀ C E)
      ((experiment.data.data.η b) * (C t * dC - (C t) ^ 2 / (experiment.data.data.τ a)) *
        wearValue (experiment.data.data.η b) (experiment.data.data.τ a) C₀ v₀ C E t) t := by
  exact wearValue_solves (η := experiment.data.data.η b) (τ := experiment.data.data.τ a) (C₀ :=
    C₀) (v₀ := v₀) (C := C) (E := E) (t := t) (dC := dC) (hC := hC) (hE := hE)

/-- For any case of noise. At the constant case this theorem is
`result_04_32_reference`. -/
theorem result_04_32_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {J lowPool highPool g start need : ℝ}
    (hJ : 0 < J)
    (hP : 0 < lowPool)
    (hcost : lowPool < highPool)
    (hs : start < need)
    (hreach : need < J / highPool - g) :
    passageTime (experiment.data.data.activity.ν) (J / lowPool - g) start need <
      passageTime (experiment.data.data.activity.ν) (J / highPool - g) start need := by
  exact distractor_reference_delay (ν := experiment.data.data.activity.ν) (J := J) (lowPool :=
    lowPool) (highPool := highPool) (g := g) (start := start) (need := need) (hν :=
    experiment.data.data.activity.ν_pos) (hJ := hJ) (hP := hP) (hcost := hcost) (hs := hs) (hreach
    := hreach)

/-- For any case of noise. At the constant case this theorem is
`result_04_20_live`. -/
theorem result_04_20_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (baseline : ReportPlan C.run m)
    (practice : ReportPlan C.run r)
    (word : Fin N)
    (fullOmissionRetentionRecallCalibration : baseline.Margins ∧ practice.Margins)
    (referenceRecallCoding : ∀ z, reported (baseline.label z) word ∧
      ¬reported (practice.label z) word) :
    1-2*C.run.control.failure ≤ C.run.data.μ.real {z | reported (baseline.observed z) word}-
      C.run.data.μ.real {z | reported (practice.observed z) word} := by
  exact live_04_20 (C := C.run) (m := m) (r := r) (baseline := baseline) (practice := practice)
    (word := word) (fullOmissionRetentionRecallCalibration :=
    fullOmissionRetentionRecallCalibration) (referenceRecallCoding := referenceRecallCoding)

/-- For any case of noise. At the constant case this theorem is
`result_04_21_live`. -/
theorem result_04_21_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (suppression : ReportPlan C.run m)
    (expression : ReportPlan C.run r)
    (ns : Ω → (Fin m → Fin N ⊕ Unit) → ℝ)
    (ne : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    (ts ds te de H : ℝ)
    (renewalResetAndBetweenReturnCalibration : suppression.Margins ∧ expression.Margins)
    (renewedThoughtCoding : ∀ z ∈ C.run.good,
      (periodicReportCount ts ds H : ℝ) ≤ suppression.predicted ns z ∧
      expression.predicted ne z ≤ (periodicReportCount te de H : ℝ)) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (periodicReportCount ts ds H : ℝ)-(periodicReportCount te de H : ℝ) ≤
        suppression.read ns z-expression.read ne z} := by
  exact live_04_21 (C := C.run) (m := m) (r := r) (suppression := suppression) (expression :=
    expression) (ns := ns) (ne := ne) (ts := ts) (ds := ds) (te := te) (de := de) (H := H)
    (renewalResetAndBetweenReturnCalibration := renewalResetAndBetweenReturnCalibration)
    (renewedThoughtCoding := renewedThoughtCoding)

/-- For any case of noise. At the constant case this theorem is
`result_04_21_live_renewed`. -/
theorem result_04_21_live_renewed_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (P : ReportPlan C.run m)
    (Q : ReportPlan C.run r)
    (word : Fin N)
    (a b reset : ℝ)
    (f : Ω → (Fin m → Fin N ⊕ Unit) → ℝ)
    (g : Ω → (Fin r → Fin N ⊕ Unit) → ℝ)
    {gap : ℝ}
    (renewalResetAndBetweenReturnCalibration : P.Margins ∧ Q.Margins)
    (renewedThoughtCoding : ∀ z ∈ C.run.good, gap ≤ P.predicted f z-Q.predicted g z)
    (renewedThoughtReadIdentification :
      nativeRenewedCount C.run word a reset = P.read f ∧
      nativeRenewedCount C.run word b reset = Q.read g) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      gap ≤ nativeRenewedCount C.run word a reset z-nativeRenewedCount C.run word b reset z} := by
  exact live_04_21_renewed (C := C.run) (m := m) (r := r) (P := P) (Q := Q) (word := word) (a :=
    a) (b := b) (reset := reset) (f := f) (g := g) (gap := gap)
    (renewalResetAndBetweenReturnCalibration := renewalResetAndBetweenReturnCalibration)
    (renewedThoughtCoding := renewedThoughtCoding) (renewedThoughtReadIdentification :=
    renewedThoughtReadIdentification)

/-- For any case of noise. At the constant case this theorem is
`result_04_22_live`. -/
theorem result_04_22_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m : ℕ}
    (P : ReportPlan C.run m)
    (confirmed partialInfo comparison : (Fin m → Fin N ⊕ Unit) → Prop)
    (hT : MeasurableSet {z | confirmed (P.observed z)})
    (positive : 0 < C.run.data.μ.real {z | confirmed (P.observed z)})
    (partialConfirmationCalibration : P.Margins)
    (referenceProtocol : ∀ z, confirmed (P.label z) ∧ partialInfo (P.label z) ∧
      ¬comparison (P.label z)) :
    (1-2*C.run.control.failure)/C.run.data.μ.real {z | confirmed (P.observed z)} ≤
      (cond C.run.data.μ {z | confirmed (P.observed z)}).real {z | partialInfo (P.observed z)}-
      (cond C.run.data.μ {z | confirmed (P.observed z)}).real {z | comparison (P.observed z)} :=
        by
  exact live_04_22 (C := C.run) (m := m) (P := P) (confirmed := confirmed) (partialInfo :=
    partialInfo) (comparison := comparison) (partialConfirmationCalibration :=
    partialConfirmationCalibration) (referenceProtocol := referenceProtocol) (hT := hT) (positive
    := positive)

/-- For any case of noise. At the constant case this theorem is
`result_04_23_live`. -/
theorem result_04_23_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (P : ReportPlan C.run 2)
    (old did : Fin N)
    (ΘO ΘD : Ω → ℝ)
    (zOlo zDlo zOhi zDhi Flo Fhi : ℝ)
    (criterionLaw : Measurable ΘO ∧ Measurable ΘD ∧
      C.run.data.μ.real {z | ΘO z ≤ zOlo ∧ ΘD z ≤ zDlo} = Flo ∧
      C.run.data.μ.real {z | ΘO z ≤ zOhi ∧ ΘD z ≤ zDhi} = Fhi)
    (sourceAndImageryReportCalibration : P.Margins)
    (referenceRectangles : ∀ z ∈ C.run.good,
      ((ΘO z ≤ zOlo ∧ ΘD z ≤ zDlo) → P.label z 0 = .inl old ∧ P.label z 1 = .inl did) ∧
      ((P.label z 0 = .inl old ∧ P.label z 1 = .inl did) → ΘO z ≤ zOhi ∧ ΘD z ≤ zDhi)) :
    Flo-C.run.control.failure ≤
      C.run.data.μ.real {z | P.observed z 0 = .inl old ∧ P.observed z 1 = .inl did} ∧
    C.run.data.μ.real {z | P.observed z 0 = .inl old ∧ P.observed z 1 = .inl did} ≤
      Fhi+C.run.control.failure := by
  rw [← criterionLaw.2.2.1,← criterionLaw.2.2.2]
  apply criterion_probability_sandwich C.run.data.μ C.run.good _ _ _
    (learningRun_good_spec C.run).2.2
  · intro z hz
    change P.observed z 0 = _ ∧ P.observed z 1 = _
    rw [reportPlan_plan_agreement C.run P sourceAndImageryReportCalibration z hz.1]
    exact (referenceRectangles z hz.1).1 hz.2
  · intro z hz
    apply (referenceRectangles z hz.1).2
    simpa [reportPlan_plan_agreement C.run P sourceAndImageryReportCalibration z hz.1] using hz.2

/-- For any case of noise. At the constant case this theorem is
`result_04_24_live`. -/
theorem result_04_24_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (x rivalX w rivalW : CoordinateIndex (Fin N) n T Λ)
    {s t gx gw : ℝ}
    (hs : s ∈ Icc 0 (C.run.horizon : ℝ))
    (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (activityMargin : 4*C.run.control.error < gx)
    (linkMargin : 4*C.run.control.error < gw)
    (fullCoefficientGrowthCalibration : ∀ z ∈ C.run.good,
      gx ≤ (C.run.refCoordinate z x t-C.run.refCoordinate z rivalX t)-
        (C.run.refCoordinate z x s-C.run.refCoordinate z rivalX s) ∧
      gw ≤ (C.run.refCoordinate z w t-C.run.refCoordinate z rivalW t)-
        (C.run.refCoordinate z w s-C.run.refCoordinate z rivalW s)) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z x s-C.run.coordinate z rivalX s < C.run.coordinate z x t-C.run.coordinate
        z rivalX t ∧
      C.run.coordinate z w s-C.run.coordinate z rivalW s < C.run.coordinate z w t-C.run.coordinate
        z rivalW t} := by
  exact live_04_24 (C := C.run) (x := x) (rivalX := rivalX) (w := w) (rivalW := rivalW) (s := s)
    (t := t) (gx := gx) (gw := gw) (hs := hs) (ht := ht) (fullCoefficientGrowthCalibration :=
    fullCoefficientGrowthCalibration) (activityMargin := activityMargin) (linkMargin :=
    linkMargin)

/-- For any case of noise. At the constant case this theorem is
`result_04_26_live`. -/
theorem result_04_26_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.run.data.reads.attention)
    (i : Fin N)
    {rate p0 Q gamma : ℝ}
    (hr : 0 < rate)
    (hQ : 0 < Q)
    (hreach : Q < p0^2/(2*rate))
    (margin : C.run.control.scoreError _ hY < gamma)
    (wearExposureScoreCalibration : ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      Q ≤ p0^2/(2*rate)*(1-Real.exp (-(2*rate)*t)) →
        C.run.refAttention z i t ≤ C.run.data.reads.attentionBar-gamma) :
    let finish := passageTime (2*rate) (p0^2/(2*rate)) 0 Q
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k t, finish ≤ t → ((C.run.focus z).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), finish+C.run.data.pause true ≤ t →
        (C.run.data.toPhysicalNoiseData.globalData z).pulse t i = 0)} := by
  exact live_04_26 (C := C.run) (hY := hY) (i := i) (rate := rate) (p0 := p0) (Q := Q) (gamma :=
    gamma) (hr := hr) (hQ := hQ) (hreach := hreach) (margin := margin)
    (wearExposureScoreCalibration := wearExposureScoreCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_04_28_live`. -/
theorem result_04_28_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (stop : ReportPlan C.run m)
    (continued : ReportPlan C.run r)
    (correct : Fin N)
    (wrongBindingRetentionReadCalibration : stop.Margins ∧ continued.Margins)
    (referenceReversal : ∀ z, reported (stop.label z) correct ∧
      ¬reported (continued.label z) correct) :
    1-2*C.run.control.failure ≤ C.run.data.μ.real {z | reported (stop.observed z) correct}-
      C.run.data.μ.real {z | reported (continued.observed z) correct} := by
  exact live_04_28 (C := C.run) (m := m) (r := r) (stop := stop) (continued := continued) (correct
    := correct) (wrongBindingRetentionReadCalibration := wrongBindingRetentionReadCalibration)
    (referenceReversal := referenceReversal)

/-- For any case of noise. At the constant case this theorem is
`result_04_32_live`. -/
theorem result_04_32_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (high : RetainedTrials C.run m)
    (neutral : RetainedTrials C.run r)
    (rewardCaptureRetainedCalibration : high.Calibration ∧ neutral.Calibration) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty ∧
      high.lower-neutral.upper ≤ high.mean z-neutral.mean z} := by
  exact live_04_32 (C := C.run) (m := m) (r := r) (high := high) (neutral := neutral)
    (rewardCaptureRetainedCalibration := rewardCaptureRetainedCalibration)

/-- For any case of noise. At the constant case this theorem is
`result_04_32_live_mean`. -/
theorem result_04_32_live_mean_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    {m r : ℕ}
    (high : RetainedTrials C.run m)
    (neutral : RetainedTrials C.run r)
    {H : ℝ}
    (hH : 0 ≤ H)
    (retainedCorrectProtocol : ∀ z,
      (∀ q ∈ high.selected z, high.time z q ∈ Icc 0 H) ∧
      (∀ q ∈ neutral.selected z, neutral.time z q ∈ Icc 0 H))
    (sourceGap : 0 ≤ high.lower-neutral.upper)
    (hQ : MeasurableSet {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (positive : 0 < C.run.data.μ.real
      {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (actualUI : Integrable (fun z ↦ high.mean z-neutral.mean z)
      (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}))
    (rewardCaptureRetainedCalibration : high.Calibration ∧ neutral.Calibration) :
    (high.lower-neutral.upper)*(1-C.run.control.failure)-H*C.run.control.failure ≤
      ∫ z, high.mean z-neutral.mean z ∂
        (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}) := by
  exact live_04_32_mean (C := C.run) (m := m) (r := r) (high := high) (neutral := neutral) (H :=
    H) (hH := hH) (rewardCaptureRetainedCalibration := rewardCaptureRetainedCalibration)
    (retainedCorrectProtocol := retainedCorrectProtocol) (sourceGap := sourceGap) (hQ := hQ)
    (positive := positive) (actualUI := actualUI)

/-- For any case of noise. At the constant case this theorem is
`result_04_33_live`. -/
theorem result_04_33_live_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.run.data.reads.attention)
    (examined wrong : Fin N)
    (k : ℕ)
    {L U finish : ℝ}
    (retainedWrongReadCalibration : LearningWindowCalibration C.run k wrong L U)
    (otherContentWearCalibration : ∀ z ∈ C.run.good, ∀ t ∈ Icc finish (C.run.horizon : ℝ),
      C.run.refAttention z examined t < C.run.data.reads.attentionBar-C.run.control.scoreError _
        hY) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act k wrong L U ∧
      (∀ j t, finish ≤ t → ((C.run.focus z).search j).event ≠ some (t,examined)) ∧
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), finish+C.run.data.pause true ≤ t →
        (C.run.data.toPhysicalNoiseData.globalData z).pulse t examined = 0)} := by
  exact live_04_33 (C := C.run) (hY := hY) (examined := examined) (wrong := wrong) (k := k) (L :=
    L) (U := U) (finish := finish) (retainedWrongReadCalibration := retainedWrongReadCalibration)
    (otherContentWearCalibration := otherContentWearCalibration)

end
end MindFormal
