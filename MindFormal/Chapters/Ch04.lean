import MindFormal.Chapters.Ch04.ExaminationEndings.PairedComparisons
import MindFormal.Chapters.Ch04.OmissionTests.TC7Obstruction
import MindFormal.Example.OmissionTests.TC7Event
import MindFormal.Chapters.Ch04.ReferencePersistence
import MindFormal.Chapters.Ch04.OwnThoughtTermination
import MindFormal.Chapters.Ch04.Proofs
import MindFormal.Run.ChapterBundles
import MindTag
import MindFormal.Chapters.Ch04.Reports
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Equations.Growth
import MindFormal.Chapters.Ch04.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 4's statements: every theorem tagged for a chapter 4 entry, with its reading (its
docstring) and its tag. A theorem about noise applies its general form (`…_general`, for any case
of noise meeting the interface) at constant noise; the general forms are in `Chapters/Ch04/Proofs`.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.20; ORDER 1889. admission-and-adapter: none. own condition: initial, loss, delayPractice,
baselineLoss, delayBase, practiced, base, hp, hb, hm. supplied step: none. 04.20 R2-R3:
charging practice loss, baseline movement and both retention budgets yields a strict test-
time link separation. Actual recall still needs the two links to straddle the native report
boundary, not just differ.  This is general reference algebra. Admission/ground/world/start
would be unused; the record states the missing admitted-specific reference identification. -/
@[clause "04.20"]
theorem result_04_20_reference {initial loss delayPractice baselineLoss delayBase practiced base :
  ℝ}
    (hp : practiced ≤ initial - loss + delayPractice)
    (hb : initial - baselineLoss - delayBase ≤ base)
    (hm : delayPractice + baselineLoss + delayBase < loss) :
    practiced < base := by
  exact retained_practice_loss (initial := initial) (loss := loss) (delayPractice :=
    delayPractice) (baselineLoss := baselineLoss) (delayBase := delayBase) (practiced :=
    practiced) (base := base) (hp := hp) (hb := hb) (hm := hm)

/-- 04.21; ORDER 1890, S123 F15. admission-and-adapter: none. own condition: first, period, H,
hp, n. supplied step: none. For a positive period, any real first time and horizon, and a
nonnegative integer index n, n is below the reference floor count exactly when
first+n·period is at or before the horizon. This is the reference integer-boundary
identity, including equality; it constructs no actual renewed-thought reports. -/
@[clause "04.21"]
theorem result_04_21_reference {first period H : ℝ}
    (hp : 0 < period)
    (n : ℕ) :
    n < periodicReportCount first period H ↔ first + (n : ℝ) * period ≤ H := by
  exact periodic_report_membership (first := first) (period := period) (H := H) (hp := hp) (n :=
    n)

/-- 04.22; ORDER 1890, S123 F16. admission-and-adapter: none. own condition: H, hH, gap, loss,
accumulated, hg, ha, ha0, hg0. supplied step: none. On [0,H], H≥0, suppose the gap has
derivative −loss·gap, an accumulated-loss curve has derivative loss and starts at zero,
and the gap starts positive. The gap remains positive at H; this is the
matched-coefficient positivity ingredient of 04.22 and the statement gives no quantitative
exponential identity. -/
@[clause "04.22"]
theorem result_04_22_reference {H : ℝ}
    (hH : 0 ≤ H)
    (gap loss accumulated : ℝ → ℝ)
    (hg : ∀ t ∈ Set.Icc 0 H, HasDerivAt gap (-loss t * gap t) t)
    (ha : ∀ t ∈ Set.Icc 0 H, HasDerivAt accumulated (loss t) t)
    (ha0 : accumulated 0 = 0)
    (hg0 : 0 < gap 0) :
    0 < gap H := by
  exact feedback_gap_persists (H := H) (hH := hH) (gap := gap) (loss := loss) (accumulated :=
    accumulated) (hg := hg) (ha := ha) (ha0 := ha0) (hg0 := hg0)

/-- 04.23; ORDER 1889. admission-and-adapter: none. own condition: rate, final, initial,
duration, small, large, hr, hd, hi, hn. supplied step: none. 04.23 F2: the matched-
coefficient reference link grows by the exact positive exponential difference between two
imagery doses. Both episodes' duration and rate are positive and the initial link is below
equilibrium; gaps, source-route learning and reporting criteria still need their budgets.
This is general reference algebra. Admission/ground/world/start would be unused; the record
states the missing admitted-specific reference identification. -/
@[clause "04.23"]
theorem result_04_23_reference {rate final initial duration : ℝ}
    {small large : ℕ}
    (hr : 0 < rate)
    (hd : 0 < duration)
    (hi : initial < final)
    (hn : small < large) :
    referenceActivity rate final initial ((large : ℝ) * duration) -
      referenceActivity rate final initial ((small : ℝ) * duration) =
      (final - initial) * (Real.exp (-rate * ((small : ℝ) * duration)) -
        Real.exp (-rate * ((large : ℝ) * duration))) ∧
    referenceActivity rate final initial ((small : ℝ) * duration) <
      referenceActivity rate final initial ((large : ℝ) * duration) := by
  exact imagery_dose_gain (rate := rate) (final := final) (initial := initial) (duration :=
    duration) (small := small) (large := large) (hr := hr) (hd := hd) (hi := hi) (hn := hn)

/-- 04.24; ORDER 1890, R177. Admission-and-adapter: none. Own conditions: the four
independent positive real coefficients μ₁, μ₂, γ₁, γ₂ and their positivity proofs.
Supplied steps: none. The homogeneous reference growth rate has the displayed formula
and is positive exactly when the cross-feed product exceeds the loss product. The first
loss μ₁ is independent of the activity rate. This proves the reference rate formula and
sign test; identifying coefficients with a particular admitted reference, the finite
return envelope, saturation and noisy growth remain separate. -/
@[clause "04.24" 3]
theorem result_04_24_reference {μ₁ μ₂ γ₁ γ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    growthRate μ₁ μ₂ γ₁ γ₂ =
      (-(μ₁ + μ₂) + Real.sqrt ((μ₁ - μ₂)^2 + 4*γ₁*γ₂))/2 ∧
    (0 < growthRate μ₁ μ₂ γ₁ γ₂ ↔ μ₁*μ₂ < γ₁*γ₂) := by
  constructor
  · rfl
  · exact growthRate_pos_iff hμ₁ hμ₂ hγ₁ hγ₂

/-- 04.24; ORDER 1890, R177. Admission-and-adapter: the admitted experiment, including
its finite indices, instance, admission, constant amplitudes, probability ground,
completion, world and physical start. Own conditions: μ₂, γ₁, γ₂ and their strict
positivity. Supplied steps: none. In the equal-rates special case where the first loss is
the admitted experiment's activity rate ν, the reference growth rate is positive exactly
when γ₁γ₂ exceeds νμ₂. Admission supplies ν>0. This retained special case is not the
entry's independent-loss-rate formula or a theorem of global noisy growth. -/
@[clause "04.24"]
theorem result_04_24_reference_equal_rates (experiment : AdmittedExperiment Ω N n T Λ J)
    {μ₂ γ₁ γ₂ : ℝ}
    (hμ₂ : 0 < μ₂)
    (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) :
    0 < growthRate (experiment.data.data.activity.ν) μ₂ γ₁ γ₂ ↔ (experiment.data.data.activity.ν)
      * μ₂ < γ₁ * γ₂ :=
  result_04_24_reference_equal_rates_general experiment.toNoise hμ₂ hγ₁ hγ₂

/-- 04.26; ORDER 1890, S123 F17. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment. own condition: N, n, b, a, C₀,
v₀, C, E, t, dC, hC, hE. supplied step: none. For an admitted experiment's chosen element
rate η and horizon τ, the displayed exponential reference value has derivative
η[p·p′−p²/τ]v at any time where presence p has the supplied derivative and accumulated
exposure has derivative p². This is the scalar reference derivative identity, for
arbitrary reference constants; the derivative premises must hold throughout an interval to
obtain a solution there. -/
@[clause "04.26"]
theorem result_04_26_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (b : Fin n)
    (a : T)
    (C₀ v₀ : ℝ)
    (C E : ℝ → ℝ)
    (t dC : ℝ)
    (hC : HasDerivAt C dC t)
    (hE : HasDerivAt E ((C t) ^ 2) t) :
    HasDerivAt (wearValue (experiment.data.data.η b) (experiment.data.data.τ a) C₀ v₀ C E)
      ((experiment.data.data.η b) * (C t * dC - (C t) ^ 2 / (experiment.data.data.τ a)) *
        wearValue (experiment.data.data.η b) (experiment.data.data.τ a) C₀ v₀ C E t) t :=
  result_04_26_reference_general experiment.toNoise b a C₀ v₀ C E t dC hC hE

/-- 04.28; ORDER 1889. admission-and-adapter: none. own condition: gain, minimum, factor, bound,
hm, hg, hb, hf. supplied step: none. 04.28, 05.21. If the complete writer bracket is at
least a nonnegative bound and its gain is at least a nonnegative minimum, their product is
at least the product of those two bounds. This is the lower-product algebra used in 04.28
and 05.21; it includes a zero bracket bound.  This is general reference algebra.
Admission/ground/world/start would be unused; the record states the missing admitted-
specific reference identification. -/
@[clause "04.28"]
theorem result_04_28_reference {gain minimum factor bound : ℝ}
    (hm : 0 ≤ minimum)
    (hg : minimum ≤ gain)
    (hb : 0 ≤ bound)
    (hf : bound ≤ factor) :
    minimum * bound ≤ gain * factor := by
  exact writer_drift_lower (gain := gain) (minimum := minimum) (factor := factor) (bound := bound)
    (hm := hm) (hg := hg) (hb := hb) (hf := hf)

/-- 04.32; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: J, lowPool, highPool, g, start, need, hJ, hP, hcost, hs, hreach.
supplied step: none. 04.32 C7-C9: the valued-distractor reference's larger other-input pool
delays a matched correct response while both targets remain reachable. This composes full-
pool cost with I's crossing time; it does not establish the preceding colour acquisition,
first capture or the retained-trial mean. -/
@[clause "04.32"]
theorem result_04_32_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {J lowPool highPool g start need : ℝ}
    (hJ : 0 < J)
    (hP : 0 < lowPool)
    (hcost : lowPool < highPool)
    (hs : start < need)
    (hreach : need < J / highPool - g) :
    passageTime (experiment.data.data.activity.ν) (J / lowPool - g) start need <
      passageTime (experiment.data.data.activity.ν) (J / highPool - g) start need :=
  result_04_32_reference_general experiment.toNoise hJ hP hcost hs hreach

/-- 04.33; ORDER 1889. admission-and-adapter: none. own condition: base, χ, Γ, need, loss, t,
trained, retained, hχ, hΓ, ht, hg, hr. supplied step: none. 04.33: a growth lower bound and
a later retention-loss bound imply the test-time useful link once the bad-duration
inequality is strict. The native choice still requires full-pool and search margins, not
just this link threshold.  This is general reference algebra. Admission/ground/world/start
would be unused; the record states the missing admitted-specific reference identification. -/
@[clause "04.33" 2]
theorem result_04_33_reference {base χ Γ need loss t trained retained : ℝ}
    (hχ : 0 < χ)
    (hΓ : 0 < Γ)
    (ht : Real.log (max 1 ((need + loss - base) / χ)) / Γ < t)
    (hg : base + χ * Real.exp (Γ * t) ≤ trained)
    (hr : trained - loss ≤ retained) :
    need < retained := by
  exact bad_duration_link (base := base) (χ := χ) (Γ := Γ) (need := need) (loss := loss) (t := t)
    (trained := trained) (retained := retained) (hχ := hχ) (hΓ := hΓ) (ht := ht) (hg := hg) (hr :=
    hr)

/-- 04.20; ORDER 1890, S123 F18. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, r, baseline,
practice, word. supplied step: fullOmissionRetentionRecallCalibration,
referenceRecallCoding. With the supplied practice/baseline report margins and reference
coding that includes the word in baseline and omits it in practice, baseline recall
probability minus practice recall probability is at least 1−2ε. Strict recall reduction
follows when ε<1/2; the learning, retention and coding identifications remain supplied and
the rest of 04.20 is not proved here. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R177: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "04.20" if fullOmissionRetentionRecallCalibration referenceRecallCoding]
theorem result_04_20_live (C : AdmittedLearning Ω N n T Λ J)
    {m r : ℕ}
    (baseline : ReportPlan C.run m)
    (practice : ReportPlan C.run r)
    (word : Fin N)
    (fullOmissionRetentionRecallCalibration : baseline.Margins ∧ practice.Margins)
    (referenceRecallCoding : ∀ z, reported (baseline.label z) word ∧
      ¬reported (practice.label z) word) :
    1-2*C.run.control.failure ≤ C.run.data.μ.real {z | reported (baseline.observed z) word}-
      C.run.data.μ.real {z | reported (practice.observed z) word} :=
  result_04_20_live_general C.toNoise baseline practice word fullOmissionRetentionRecallCalibration
    referenceRecallCoding

/-- 04.21; ORDER 1890, S123 F19. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, r, suppression,
expression, ns, ne, ts, ds, te, de, H. supplied step:
renewalResetAndBetweenReturnCalibration, renewedThoughtCoding. Given the supplied margins
for two report plans and reference coding bounded below and above by the stated periodic
counts, their actual real read difference is at least the reference count difference with
probability at least 1−ε. The read functions are arbitrary; identifying them with
renewed-thought counts is a further protocol step, so neither a strict increase nor the
whole rebound Claim is proved. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R177: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "04.21" if renewalResetAndBetweenReturnCalibration renewedThoughtCoding]
theorem result_04_21_live (C : AdmittedLearning Ω N n T Λ J)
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
        suppression.read ns z-expression.read ne z} :=
  result_04_21_live_general C.toNoise suppression expression ns ne ts ds te de H
    renewalResetAndBetweenReturnCalibration renewedThoughtCoding

/-- 04.21; ORDER 1890, S123 F20. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, r, P, Q, word,
a, b, reset, f, g, gap. supplied step: renewalResetAndBetweenReturnCalibration,
renewedThoughtCoding, renewedThoughtReadIdentification. Given supplied report margins, a
reference read difference at least gap on the good event, and identities of both actual
reads with the two native reset-qualified counts, the actual count difference is at least
gap with probability at least 1−ε. The count identities remain supplied; gap need not be a
floor expression or positive, and this is only the finite count transfer. ORDER 1890
hypothesis review: C.reference: admission-and-adapter (R177: verified reference/control
restrict the application; their source identification remains separate.); C.control:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "04.21" if renewalResetAndBetweenReturnCalibration renewedThoughtCoding
  renewedThoughtReadIdentification]
theorem result_04_21_live_renewed (C : AdmittedLearning Ω N n T Λ J)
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
      gap ≤ nativeRenewedCount C.run word a reset z-nativeRenewedCount C.run word b reset z} :=
  result_04_21_live_renewed_general C.toNoise P Q word a b reset f g
    renewalResetAndBetweenReturnCalibration renewedThoughtCoding renewedThoughtReadIdentification

/-- 04.22; ORDER 1890, S123 F21. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, P, confirmed,
partialInfo, comparison, hT, positive. supplied step: partialConfirmationCalibration,
referenceProtocol. For any three report predicates, a measurable positive-mass
conditioning event, supplied report margins, and reference labels satisfying confirmed and
partialInfo but not comparison, the conditional partialInfo probability minus comparison
probability is at least (1−2ε)/P(confirmed). A strict advantage needs ε<1/2, and
identifying those predicates with the entry's reported state, later confirmation and
partial knowledge remains a protocol interpretation. ORDER 1890 hypothesis review:
C.reference: admission-and-adapter (R177: verified reference/control restrict the
application; their source identification remains separate.); C.control:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "04.22" 2 if partialConfirmationCalibration referenceProtocol]
theorem result_04_22_live (C : AdmittedLearning Ω N n T Λ J)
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
  result_04_22_live_general C.toNoise P confirmed partialInfo comparison hT positive
    partialConfirmationCalibration referenceProtocol

/-- 04.23; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: P, old, did, ΘO, ΘD, zOlo, zDlo, zOhi, zDhi, Flo,
Fhi. supplied step: sourceAndImageryReportCalibration, referenceRectangles. Retained
result, with the scope corrections below: 04.23 F4: two actual OLD/DID slots have the
joint criterion-CDF sandwich. criterionLaw supplies the measurable preparation rectangle
masses; sourceAndImageryReportCalibration supplies native margins and referenceRectangles
identifies the reference codes. These steps remain supplied. Adjacency is not asserted.
Omitted _consecutive: consecutive OLD/DID slots; the rectangle transfer does not use
adjacency. ORDER 1890 hypothesis review: criterionLaw: own condition (R177: measurable
criterion rectangle masses are an own preparation condition.); C.reference:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R177: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "04.23" if sourceAndImageryReportCalibration referenceRectangles]
theorem result_04_23_live (C : AdmittedLearning Ω N n T Λ J)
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
      Fhi+C.run.control.failure :=
  result_04_23_live_general C.toNoise P old did ΘO ΘD zOlo zDlo zOhi zDhi Flo Fhi criterionLaw
    sourceAndImageryReportCalibration referenceRectangles

/-- 04.24; ORDER 1890, S123 F22. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, x, rivalX, w,
rivalW, s, t, gx, gw, hs, ht, activityMargin, linkMargin. supplied step:
fullCoefficientGrowthCalibration. For four designated state coordinates and two times in
the horizon, suppose the supplied reference differences increase from the first named time
to the second by at least gx and gw, each greater than four times the state error. Both
actual differences are strictly larger at the second named time with probability at least
1−ε; using activity and relation coordinates and interpreting the times chronologically
are specializations, while the coefficient-to-reference step remains supplied. ORDER 1890
hypothesis review: C.reference: admission-and-adapter (R177: verified reference/control
restrict the application; their source identification remains separate.); C.control:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "04.24" 1 if fullCoefficientGrowthCalibration]
theorem result_04_24_live (C : AdmittedLearning Ω N n T Λ J)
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
        z rivalW t} :=
  result_04_24_live_general C.toNoise x rivalX w rivalW hs ht activityMargin linkMargin
    fullCoefficientGrowthCalibration

/-- 04.26; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: hY, i, rate, p0, Q, gamma, hr, hQ, hreach,
margin. supplied step: wearExposureScoreCalibration. 04.26 R2--R6: the exposure clock is
derived, then all future native returns of i are excluded and its pulse expires within
rho, through H. wearExposureScoreCalibration names the missing full-III one-thought scalar
identification and transformed innovation/value budget that imply the reference attention
bound once exposure exceeds Q. gamma>EY is explicit. This is finite-horizon cessation,
with neither a perpetual claim nor a mean. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R177: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "04.26" 3 4 if wearExposureScoreCalibration]
theorem result_04_26_live (C : AdmittedLearning Ω N n T Λ J)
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
        (C.run.data.toPhysicalBrownianData.globalData z).pulse t i = 0)} :=
  result_04_26_live_general C.toNoise hY i hr hQ hreach margin wearExposureScoreCalibration

/-- 04.28; ORDER 1890, S123 F23. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, r, stop,
continued, correct. supplied step: wrongBindingRetentionReadCalibration,
referenceReversal. With supplied stop/continue report margins and reference coding that
reports correct under stop and omits it under continue, the difference in probability of
at least one correct report is at least 1−2ε. It is a strict loss when ε<1/2; acquisition,
retention, first-response interpretation and the protected comparison need their own
identifications. ORDER 1890 hypothesis review: C.reference: admission-and-adapter (R177:
verified reference/control restrict the application; their source identification remains
separate.); C.control: admission-and-adapter (R177: verified reference/control restrict
the application; their source identification remains separate.). -/
@[clause "04.28" if wrongBindingRetentionReadCalibration referenceReversal]
theorem result_04_28_live (C : AdmittedLearning Ω N n T Λ J)
    {m r : ℕ}
    (stop : ReportPlan C.run m)
    (continued : ReportPlan C.run r)
    (correct : Fin N)
    (wrongBindingRetentionReadCalibration : stop.Margins ∧ continued.Margins)
    (referenceReversal : ∀ z, reported (stop.label z) correct ∧
      ¬reported (continued.label z) correct) :
    1-2*C.run.control.failure ≤ C.run.data.μ.real {z | reported (stop.observed z) correct}-
      C.run.data.μ.real {z | reported (continued.observed z) correct} :=
  result_04_28_live_general C.toNoise stop continued correct wrongBindingRetentionReadCalibration
    referenceReversal

/-- 04.32; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: m, r, high, neutral. supplied step:
rewardCaptureRetainedCalibration. 04.32 C9--C11 finite clause: both retained groups are
nonempty and their actual means differ by at least RHminus-RNplus with probability
>=1-epsilon. rewardCaptureRetainedCalibration names the missing complete training/first-
focus/response margin and selection-nonemptiness proof. ORDER 1890 hypothesis review:
C.reference: admission-and-adapter (R177: verified reference/control restrict the
application; their source identification remains separate.); C.control:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "04.32" if rewardCaptureRetainedCalibration]
theorem result_04_32_live (C : AdmittedLearning Ω N n T Λ J)
    {m r : ℕ}
    (high : RetainedTrials C.run m)
    (neutral : RetainedTrials C.run r)
    (rewardCaptureRetainedCalibration : high.Calibration ∧ neutral.Calibration) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty ∧
      high.lower-neutral.upper ≤ high.mean z-neutral.mean z} :=
  result_04_32_live_general C.toNoise high neutral rewardCaptureRetainedCalibration

/-- 04.32; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: m, r, high, neutral, H, hH,
retainedCorrectProtocol, sourceGap, hQ, positive, actualUI. supplied step:
rewardCaptureRetainedCalibration. 04.32 C10--C11 separate mean clause: conditional on BOTH
retained groups being nonempty, their integrable bounded actual means have the source
lower gap d(1-epsilon)-H epsilon. retainedCorrectProtocol requires every retained time to
be a valid [0,H] experimental RT; empty groups are excluded. The good event's conditional
failure is derived, not assumed to equal its unconditional failure. UI is explicit and no
uncensored latency mean is asserted. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R177: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R177: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "04.32" 4 if rewardCaptureRetainedCalibration]
theorem result_04_32_live_mean (C : AdmittedLearning Ω N n T Λ J)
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
        (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}) :=
  result_04_32_live_mean_general C.toNoise high neutral hH retainedCorrectProtocol sourceGap hQ
    positive actualUI rewardCaptureRetainedCalibration

/-- 04.33; ORDER 1890, S123 F24. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, hY, examined,
wrong, k, L, U, finish. supplied step: retainedWrongReadCalibration,
otherContentWearCalibration. With locally Lipschitz attention, a supplied wrong-label
action calibration and the reference attention bound for the examined content from finish
through the horizon, the wrong action and absence of new examined-content focus events in
that remaining finite horizon hold jointly with probability at least 1−ε. Its pulse is
zero after finish+ρ through that horizon; both named calibrations remain supplied and no
permanent cessation is asserted. -/
@[clause "04.33" if retainedWrongReadCalibration otherContentWearCalibration]
theorem result_04_33_live (C : AdmittedLearning Ω N n T Λ J)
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
        (C.run.data.toPhysicalBrownianData.globalData z).pulse t examined = 0)} :=
  result_04_33_live_general C.toNoise hY examined wrong k retainedWrongReadCalibration
    otherContentWearCalibration

/-- 04.26 clause 1 (R1); ORDER O05. Admission-and-adapter: C, an admitted application whose
reference keeps learning (every writer and III continue), with its corridor control; the
attention read's local regularity is the admission's. Own conditions: content i and (R1), the
native renewal margins on the reference at every time of [0,H] on the corridor event: i's
activity at least the awareness bar plus the state error, its attention score at least the
attention bar plus the score error, and every other content that could qualify within those
errors more than twice the score error below it (LearningFocusMargin). Supplied step: none.
Conclusion: with probability at least 1-eps, for any world input, zero input included, IV
selects i at every native focus release kρ≤H, each search returning i at its release, so i's own
attention pulse is 1 throughout [0,H]: the loop renews without new evidence over the declared
finite horizon. -/
@[clause "04.26" 1]
theorem result_04_26_clause_1 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    (R1 : ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z i t) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k : ℕ, (k : ℝ) * C.run.data.pause true ≤ C.run.horizon →
        ((C.run.focus z).search k).event = some ((k : ℝ) * C.run.data.pause true, i)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalBrownianData.globalData z).pulse t i = 1} :=
  result_04_26_clause_1_general C.toNoise i R1

/-- 04.28 clause 2 (B4)-(B5), stopping; ORDER O05. Admission-and-adapter: C, the stop protocol's
admitted application with a continuing-learning reference and its corridor control. Own
conditions: the answer slot k and the correct answer; (B4) at the common read, a target window
from the released answer phase p to the deadline U≤H on the reference of every draw of the
corridor event (LearningTargetWindow, for any read): the correct output's target at least its
lower target from its start, its held curve reaching by U the activity at which its read clears
the action bar plus the score error, and every other output's target and start keeping its read
below the bar minus the error through U; answerRelease, the answer slot released inside [p,U] on
that event. Supplied step: none. Conclusion: with probability at least 1-eps the correct answer
is the native act in slot k, at a time in [p,U]. -/
@[clause "04.28" 2]
theorem result_04_28_clause_2 (C : AdmittedLearning Ω N n T Λ J) (k : ℕ)
    (correct : Fin N) {p U : ℝ}
    (B4 : ∀ z ∈ C.run.good, LearningTargetWindow C.run z correct p U)
    (answerRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k correct p U) :=
  result_04_28_clause_2_general C.toNoise k correct B4 answerRelease

/-- 04.28 clause 3 (B4)-(B5), continuing; ORDER O05. Admission-and-adapter: S and Cc, the stop and
continue protocols' admitted applications, each with a continuing-learning reference and its own
corridor control. Own conditions: answer slots ks and kc, the correct answer and the wrong early
leader, distinct (hne); (B4) for each branch at its common read: the stop branch's target window
for the correct answer and the continue branch's for the wrong one (LearningTargetWindow, any
read), each answer slot released inside its window. Supplied step: none. Conclusion: continuing
gives the correct answer in its answer slot with probability at most eps_c, and stopping's
correct-answer probability exceeds continuing's by at least 1-eps_s-eps_c, a strict loss
whenever that is positive. -/
@[clause "04.28" 3]
theorem result_04_28_clause_3 (S Cc : AdmittedLearning Ω N n T Λ J) (ks kc : ℕ)
    (correct wrong : Fin N) (hne : wrong ≠ correct) {ps Us pc Uc : ℝ}
    (stopB4 : ∀ z ∈ S.run.good, LearningTargetWindow S.run z correct ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (contB4 : ∀ z ∈ Cc.run.good, LearningTargetWindow Cc.run z wrong pc Uc)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc) :
    Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} ≤ Cc.run.control.failure ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} :=
  result_04_28_clause_3_general S.toNoise Cc.toNoise ks kc correct wrong hne stopB4 stopRelease
    contB4 contRelease

/-- 04.24 clause 5 (P6); ORDER O12 (repairs O07). Admission-and-adapter: C, an admitted application
with a continuing-learning reference and its corridor control. Own conditions: content i. Supplied
step: none; on the corridor event every noise coordinate stays within its raw allowance (the noise
driver's allowance at the control's source levels: for constant noise, the row's absolute
loadings times those levels), and the floor push is flat while the activity is positive.
Conclusion: with probability at least 1-eps, at every t in [0,H] the actual activity of i is at
most max{x_i(0),1-g}+4b_x, x_i(0) its actual start and b_x the raw allowance of its activity
coordinate (the proof gives 2b_x): every target of the one pool is below 1-g. This bounds the
finite horizon; no unlimited polarization follows. -/
@[clause "04.24" 5]
theorem result_04_24_clause_5 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) t ≤
        max (C.run.coordinate z (.inr (.inl i)) 0)
          (1 - C.run.data.toPhysicalBrownianData.data.activity.g) +
          4 * C.run.noiseAllowance (.inr (.inl i))} :=
  result_04_24_clause_5_general C.toNoise i

/-- 04.20 clause 1 (R1)–(R3); ORDER O07. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control; β in (0,1) is the admission's. Own
conditions, on the reference of every draw of the corridor event, for the practiced category c,
its unreturned member r, a comparison member r' with category c' and the test window [a,b]: (R1)
interleaved practice, q useful intervals [e(m+1)-h m, e(m+1)] in [0,H], h m≥0, on each c's
presence in [pm,pp] (pm≥0), r's prediction above its drive by sm≥0, W_rc nonnegative, r's
activity at most a0, gain at least mm≥0 and (1-β)pm sm-βa0pp≥0; before each, from the checkpoint
e m, W_rc rises by at most g m (B_gaps); from W_rc(e 0)≤w0; (R2) the delay's movement budget,
W_rc at most W_rc(e q)+Bd on [a,b], and the comparison link at least W_r'c'(e 0)-B0 on (p,U],
from W_r'c'(e 0)≥w0'; (R3) at the final test the cue c at most AF on (a,b] and c' at least aS on
(p,U] (a≤p, U≤b), the failure certificate for r at levels wF, AF (LinkedExclusion) and the
success certificate for r' at levels wS, aS (LinkedWindow), slot k released in [p,U], with w0-mm
d Σh+Σg+Bd≤wF and wS≤w0'-B0. Supplied step: none; the practice loss accumulated over the useful
intervals is derived. Conclusion: with probability at least 1-eps the comparison member is
recalled (a native act of r' in [a,b]) and the unreturned member is not; their recall
probabilities differ by at least 1-2eps. -/
@[clause "04.20" 1]
theorem result_04_20_clause_1 (C : AdmittedLearning Ω N n T Λ J)
    (r c r' c' : Fin N) (k q : ℕ) (e h g : ℕ → ℝ)
    {a b p U w0 w0' pm pp sm a0 mm Bd B0 wF wS AF aS : ℝ} (hpa : a ≤ p) (hUb : U ≤ b)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.run.horizon)
    (start : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (r, c)) (e 0) ≤ w0 ∧
      w0' ≤ C.run.refCoordinate z (.inl (r', c')) (e 0))
    (gaps : ∀ z ∈ C.run.good, ∀ m < q, C.run.refCoordinate z (.inl (r, c)) (e (m + 1) - h m) ≤
      C.run.refCoordinate z (.inl (r, c)) (e m) + g m)
    (presence : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.run.refPresence z c s ∧ C.run.refPresence z c s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (prediction : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refError z r s ≤ -sm)
    (linkSign : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ C.run.refCoordinate z (.inl (r, c)) s)
    (receiver : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ C.run.refGain z s)
    (R1 : 0 ≤ (1 - C.run.data.toPhysicalBrownianData.data.β) * pm * sm -
      C.run.data.toPhysicalBrownianData.data.β * a0 * pp)
    (delay : ∀ z ∈ C.run.good, ∀ s ∈ Icc a b,
      C.run.refCoordinate z (.inl (r, c)) s ≤ C.run.refCoordinate z (.inl (r, c)) (e q) + Bd)
    (comparison : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U,
      C.run.refCoordinate z (.inl (r', c')) (e 0) - B0 ≤ C.run.refCoordinate z (.inl (r', c')) s)
    (failureCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc a b, C.run.refAct z c s ≤ AF)
    (failureSide : ∀ z ∈ C.run.good, LinkedExclusion C.run z r c a b wF AF)
    (successCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, aS ≤ C.run.refAct z c' s)
    (successSide : ∀ z ∈ C.run.good, LinkedWindow C.run z r' c' p U wS aS)
    (successRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (R3 : w0 - mm * ((1 - C.run.data.toPhysicalBrownianData.data.β) * pm * sm -
        C.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd ≤ wF ∧
      wS ≤ w0' - B0) :
    1 - C.run.control.failure ≤ C.run.data.μ.real
      {z | nativeRecall C.run r' a b z ∧ ¬nativeRecall C.run r a b z} ∧
    1 - 2 * C.run.control.failure ≤ C.run.data.μ.real {z | nativeRecall C.run r' a b z} -
      C.run.data.μ.real {z | nativeRecall C.run r a b z} :=
  result_04_20_clause_1_general C.toNoise r c r' c' k q e h g hpa hUb hs start gaps presence hpm
    hsm prediction linkSign receiver hmm gain R1 delay comparison failureCue failureSide
    successCue successSide successRelease R3

/-- 04.20 clause 2 (R1)–(R3); ORDER O07. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control; β in (0,1) is the admission's. Own
conditions, on the reference of every draw of the corridor event, for the practiced category c,
its unreturned member r and the test window [a,b]⊆[0,H], a≥0: (R1) interleaved practice, q
useful intervals [e(m+1)-h m, e(m+1)] in [0,H], h m≥0, on each c's presence in [pm,pp] (pm≥0),
r's prediction above its drive by sm≥0, W_rc nonnegative, r's activity at most a0, gain at least
mm≥0 and (1-β)pm sm-βa0pp≥0, each preceded by a rise of at most g m from the checkpoint e m,
from W_rc(e 0)≤w0; (R2) W_rc at most W_rc(e q)+Bd on [a,b]; (R3) the cue at most AF on (a,b] and
the failure certificate for r at levels wF, AF (LinkedExclusion), with w0-mm d Σh+Σg+Bd≤wF.
Supplied step: none. Conclusion: with probability at least 1-eps the actual link W_rc at the
start a of the final test, before any test output, is already at most w0-mm d Σh+Σg+Bd+E, and r
has no native act in [a,b] in any slot: the loss is written during practice, not by test output. -/
@[clause "04.20" 2]
theorem result_04_20_clause_2 (C : AdmittedLearning Ω N n T Λ J)
    (r c : Fin N) (q : ℕ) (e h g : ℕ → ℝ) {a b w0 pm pp sm a0 mm Bd wF AF : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbH : b ≤ C.run.horizon)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ C.run.horizon)
    (start : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (r, c)) (e 0) ≤ w0)
    (gaps : ∀ z ∈ C.run.good, ∀ m < q, C.run.refCoordinate z (.inl (r, c)) (e (m + 1) - h m) ≤
      C.run.refCoordinate z (.inl (r, c)) (e m) + g m)
    (presence : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ C.run.refPresence z c s ∧ C.run.refPresence z c s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (prediction : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refError z r s ≤ -sm)
    (linkSign : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ C.run.refCoordinate z (.inl (r, c)) s)
    (receiver : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      C.run.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ C.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ C.run.refGain z s)
    (R1 : 0 ≤ (1 - C.run.data.toPhysicalBrownianData.data.β) * pm * sm -
      C.run.data.toPhysicalBrownianData.data.β * a0 * pp)
    (delay : ∀ z ∈ C.run.good, ∀ s ∈ Icc a b,
      C.run.refCoordinate z (.inl (r, c)) s ≤ C.run.refCoordinate z (.inl (r, c)) (e q) + Bd)
    (failureCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc a b, C.run.refAct z c s ≤ AF)
    (failureSide : ∀ z ∈ C.run.good, LinkedExclusion C.run z r c a b wF AF)
    (R3 : w0 - mm * ((1 - C.run.data.toPhysicalBrownianData.data.β) * pm * sm -
        C.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd ≤ wF) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inl (r, c)) a ≤ w0 - mm * ((1 -
        C.run.data.toPhysicalBrownianData.data.β) * pm * sm -
          C.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + Bd + C.run.control.error ∧
      ∀ j, z ∉ C.run.act j r a b} :=
  result_04_20_clause_2_general C.toNoise r c q e h g ha hab hbH hs start gaps presence hpm hsm
    prediction linkSign receiver hmm gain R1 delay failureCue failureSide R3

/-- 04.22 clause 1 (T1); ORDER O05. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions, on the reference of
every draw of the corridor event: the whole word w, its form fragment f and the
tip-of-the-tongue report t; (T1a) through the search window (p,U], U≤H, w's transformed input at
most g/(1-g) times the rest of the pool (so its target is zero), its start at most x0, and its
read below the action bar minus the score error while its activity is under the held curve from
x0 toward zero (wordStart, wordRead); (T1b) target windows for f and for t
(LearningTargetWindow, any read), with slots kf and kt released inside them. Supplied step:
none. Conclusion: with probability at least 1-eps the fragment and the state report are native
acts in their windows while the whole word has no native act in [p,U] in any slot: partial
access coexists with failure to produce the word. -/
@[clause "04.22" 1]
theorem result_04_22_clause_1 (C : AdmittedLearning Ω N n T Λ J) (w f t : Fin N)
    (kf kt : ℕ) {p U pf Uf pt Ut x0 : ℝ} (hp : 0 ≤ p) (hU : U ≤ C.run.horizon)
    (T1a : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, C.run.refInput z w s ≤
      C.run.data.toPhysicalBrownianData.data.activity.g /
        (1 - C.run.data.toPhysicalBrownianData.data.activity.g) * C.run.refOtherLoad z w s)
    (wordStart : ∀ z ∈ C.run.good, C.run.refAct z w p ≤ x0)
    (wordRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc p U, C.run.refAct z w s ≤
      referenceActivity C.run.data.toPhysicalBrownianData.data.activity.ν 0 x0 (s - p) →
      C.run.score z w s < C.run.data.reads.actionBar - C.run.error)
    (T1bFragment : ∀ z ∈ C.run.good, LearningTargetWindow C.run z f pf Uf)
    (fragmentRelease : ∀ z ∈ C.run.good,
      pf ≤ (C.run.schedule z).release kf ∧ (C.run.schedule z).release kf ≤ Uf)
    (T1bReport : ∀ z ∈ C.run.good, LearningTargetWindow C.run z t pt Ut)
    (reportRelease : ∀ z ∈ C.run.good,
      pt ≤ (C.run.schedule z).release kt ∧ (C.run.schedule z).release kt ≤ Ut) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act kf f pf Uf ∧
      z ∈ C.run.act kt t pt Ut ∧ ∀ k, z ∉ C.run.act k w p U} :=
  result_04_22_clause_1_general C.toNoise w f t kf kt hp hU T1a wordStart wordRead T1bFragment
    fragmentRelease T1bReport reportRelease

/-- 04.22 clause 2 (T1); ORDER O05. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions, on the reference of
every draw of the corridor event: target windows (LearningTargetWindow, any read) for the
correct form fragment f in slot kf, the state report t in slot kt and its later confirming
recognition r in slot kr, each slot released inside its window; the meaning-related comparison's
form response m excluded through the fragment window (LearningExclusion); and 2eps<1. Supplied
step: none. The conditioning event T is the reported and subsequently confirmed state: t in its
window and then r in its; it is measurable, derived from the native records. Conclusion: P(T)>0
and, conditional on T, the probability of the correct partial response exceeds that of the
comparison's by at least (1-2eps)/P(T)>0; no independence of report and partial accuracy is
assumed. -/
@[clause "04.22" 2]
theorem result_04_22_clause_2 (C : AdmittedLearning Ω N n T Λ J) (f t r m : Fin N)
    (kf kt kr : ℕ) {pf Uf pt Ut pr Ur : ℝ}
    (T1bFragment : ∀ z ∈ C.run.good, LearningTargetWindow C.run z f pf Uf)
    (fragmentRelease : ∀ z ∈ C.run.good,
      pf ≤ (C.run.schedule z).release kf ∧ (C.run.schedule z).release kf ≤ Uf)
    (T1bReport : ∀ z ∈ C.run.good, LearningTargetWindow C.run z t pt Ut)
    (reportRelease : ∀ z ∈ C.run.good,
      pt ≤ (C.run.schedule z).release kt ∧ (C.run.schedule z).release kt ≤ Ut)
    (confirmation : ∀ z ∈ C.run.good, LearningTargetWindow C.run z r pr Ur)
    (confirmationRelease : ∀ z ∈ C.run.good,
      pr ≤ (C.run.schedule z).release kr ∧ (C.run.schedule z).release kr ≤ Ur)
    (comparisonExcluded : ∀ z ∈ C.run.good, LearningExclusion C.run z m pf Uf)
    (hε : 2 * C.run.control.failure < 1) :
    0 < (1 - 2 * C.run.control.failure) /
        C.run.data.μ.real (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur) ∧
    (1 - 2 * C.run.control.failure) /
        C.run.data.μ.real (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur) ≤
      (cond C.run.data.μ (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur)).real
          (C.run.act kf f pf Uf) -
        (cond C.run.data.μ (C.run.act kt t pt Ut ∩ C.run.act kr r pr Ur)).real
          {z | ∃ k, z ∈ C.run.act k m pf Uf} :=
  result_04_22_clause_2_general C.toNoise f t r m kf kt kr T1bFragment fragmentRelease T1bReport
    reportRelease confirmation confirmationRelease comparisonExcluded hε

/-- 04.23 clause 1 (F1); ORDER O07. Admission-and-adapter: L and Nl, the list and no-list
applications, each admitted with a continuing-learning reference and its own corridor control; β
in (0,1) is the admission's. Own conditions, on the reference of every draw of each corridor
event, for the omitted lure l and the list context c: (F1) in the list branch, q useful study
intervals [e(m+1)-h m, e(m+1)] in [0,H], h m≥0, on each c's presence in [pm,pp], the lure's
activity at least xl≥0, W_lc at most wp with 0≤wp<pm, the lure's prediction error at least -Es,
Es≥0, gain at least mm≥0 and βxl(pm-wp)-(1-β)pp Es≥0; each preceded, from the checkpoint e m, by
an opposing fall of at most g m; from W_lc(e 0)≥w0; retention: W_lc at least W_lc(e q)-F on
(p,U]; at recall the context at least aS on (p,U] (a≤p, U≤b) and the success certificate for l
at levels wS, aS (LinkedWindow), slot k released in [p,U], with wS≤w0+mm d Σh-Σg-F. The no-list
branch: W_lc(0)≤w0', drift at most F'≥0 on [0,b'], the context at most AF on (a',b'], the
failure certificate at levels wF, AF (LinkedExclusion) with w0'+F'b'≤wF. Supplied step: none;
the net gain over useful and opposing intervals is derived. Conclusion: native false recall of
the lure in the list branch exceeds the no-list branch by at least 1-eps_L-eps_N. -/
@[clause "04.23" 1]
theorem result_04_23_clause_1 (L Nl : AdmittedLearning Ω N n T Λ J) (l c : Fin N)
    (k q : ℕ) (e h g : ℕ → ℝ) {a b p U a' b' w0 w0' pm pp xl wp Es mm F F' wS wF aS AF : ℝ}
    (hap : a ≤ p) (hUb : U ≤ b)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ L.run.horizon)
    (listStart : ∀ z ∈ L.run.good, w0 ≤ L.run.refCoordinate z (.inl (l, c)) (e 0))
    (opposing : ∀ z ∈ L.run.good, ∀ m < q, L.run.refCoordinate z (.inl (l, c)) (e m) - g m ≤
      L.run.refCoordinate z (.inl (l, c)) (e (m + 1) - h m))
    (presence : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ L.run.refPresence z c s ∧ L.run.refPresence z c s ≤ pp)
    (hxl : 0 ≤ xl) (lureActive : ∀ z ∈ L.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), xl ≤ L.run.refAct z l s)
    (linkCap : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      L.run.refCoordinate z (.inl (l, c)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      -Es ≤ L.run.refError z l s)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ L.run.refGain z s)
    (F1 : 0 ≤ L.run.data.toPhysicalBrownianData.data.β * xl * (pm - wp) -
      (1 - L.run.data.toPhysicalBrownianData.data.β) * pp * Es)
    (listRetention : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U,
      L.run.refCoordinate z (.inl (l, c)) (e q) - F ≤ L.run.refCoordinate z (.inl (l, c)) s)
    (recallCue : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U, aS ≤ L.run.refAct z c s)
    (recallSide : ∀ z ∈ L.run.good, LinkedWindow L.run z l c p U wS aS)
    (recallRelease : ∀ z ∈ L.run.good,
      p ≤ (L.run.schedule z).release k ∧ (L.run.schedule z).release k ≤ U)
    (listMargin : wS ≤ w0 + mm * (L.run.data.toPhysicalBrownianData.data.β * xl * (pm - wp) -
      (1 - L.run.data.toPhysicalBrownianData.data.β) * pp * Es) * ∑ m ∈ Finset.range q, h m -
        ∑ m ∈ Finset.range q, g m - F)
    (noListStart : ∀ z ∈ Nl.run.good, Nl.run.refCoordinate z (.inl (l, c)) 0 ≤ w0')
    (hF' : 0 ≤ F') (noListBudget : ∀ z ∈ Nl.run.good, ∀ s ∈ Icc 0 b',
      Nl.run.refDrift z s (.inl (l, c)) ≤ F')
    (noRecallCue : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refAct z c s ≤ AF)
    (noRecallSide : ∀ z ∈ Nl.run.good, LinkedExclusion Nl.run z l c a' b' wF AF)
    (noListMargin : w0' + F' * b' ≤ wF) :
    1 - L.run.control.failure - Nl.run.control.failure ≤
      L.run.data.μ.real {z | nativeRecall L.run l a b z} -
        Nl.run.data.μ.real {z | nativeRecall Nl.run l a' b' z} :=
  result_04_23_clause_1_general L.toNoise Nl.toNoise l c k q e h g hap hUb hs listStart opposing
    presence hxl lureActive linkCap hwp0 hwp hEs prediction hmm gain F1 listRetention recallCue
    recallSide recallRelease listMargin noListStart hF' noListBudget noRecallCue noRecallSide
    noListMargin

/-- 04.23 clause 2 (F1); ORDER O07. Admission-and-adapter: L and Nl, the list and no-list
applications, each admitted with a continuing-learning reference and its own corridor control; β
in (0,1) is the admission's. Own conditions, on the reference of every draw of each corridor
event, for the lure l, the list context c and the OLD output o: (F1) in the list branch the
reverse link W_cl gains over q useful study intervals [e(m+1)-h m, e(m+1)] in [0,H] by (B) (the
lure's presence in [pm,pp], the context's activity at least xc≥0, W_cl at most wp<pm, wp≥0, the
context's prediction error at least -Es, gain at least mm, the (B) margin), each preceded by an
opposing fall of at most g m, from W_cl(e 0)≥w0; then at least W_cl(e q)-F on (p0,U], so at
least wc≥0 when wc≤w0+mm d Σh-Σg-F. At the probe from p0≥0 (p0≤p, U≤H) the lure word's activity
at least al, the context's other input at least Bc and the rest of its pool at most Sc, from a
start zc below its derived target; the task route W_oc at least wT on (p,U] and the OLD
certificate at levels wT and the context's derived held level at p (LinkedWindow), slot k
released in [p,U]. The no-list branch: W_cl(0)≤w0', drift at most F' on [0,b'], so at most
wc'≥w0'+F'b'; at the probe the lure word at most Al, other input at most Bc', pool rest at least
Sc'>0, context start at most zc', task route at most wT', and the OLD failure certificate at
levels wT' and max{zc', derived upper target} (LinkedExclusion). Supplied step: none.
Conclusion: a native OLD act in the list branch's window exceeds one in the no-list branch's by
at least 1-eps_L-eps_N. -/
@[clause "04.23" 2]
theorem result_04_23_clause_2 (L Nl : AdmittedLearning Ω N n T Λ J) (l c o : Fin N)
    (k q : ℕ) (e h g : ℕ → ℝ) {p0 p U a' b' w0 w0' pm pp xc wp Es mm F F' wc wc' al Al Bc Bc' Sc
      Sc' zc zc' wT wT' : ℝ}
    (hp00 : 0 ≤ p0) (hp0p : p0 ≤ p) (hUH : U ≤ L.run.horizon)
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ L.run.horizon)
    (listStart : ∀ z ∈ L.run.good, w0 ≤ L.run.refCoordinate z (.inl (c, l)) (e 0))
    (opposing : ∀ z ∈ L.run.good, ∀ m < q, L.run.refCoordinate z (.inl (c, l)) (e m) - g m ≤
      L.run.refCoordinate z (.inl (c, l)) (e (m + 1) - h m))
    (presence : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ L.run.refPresence z l s ∧ L.run.refPresence z l s ≤ pp)
    (hxc : 0 ≤ xc) (contextActive : ∀ z ∈ L.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), xc ≤ L.run.refAct z c s)
    (linkCap : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      L.run.refCoordinate z (.inl (c, l)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (prediction : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      -Es ≤ L.run.refError z c s)
    (hmm : 0 ≤ mm) (gain : ∀ z ∈ L.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      mm ≤ L.run.refGain z s)
    (F1 : 0 ≤ L.run.data.toPhysicalBrownianData.data.β * xc * (pm - wp) -
      (1 - L.run.data.toPhysicalBrownianData.data.β) * pp * Es)
    (listRetention : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U,
      L.run.refCoordinate z (.inl (c, l)) (e q) - F ≤ L.run.refCoordinate z (.inl (c, l)) s)
    (hwc : 0 ≤ wc) (listMargin : wc ≤ w0 + mm * (L.run.data.toPhysicalBrownianData.data.β * xc *
      (pm - wp) - (1 - L.run.data.toPhysicalBrownianData.data.β) * pp * Es) *
        ∑ m ∈ Finset.range q, h m - ∑ m ∈ Finset.range q, g m - F)
    (hal : 0 ≤ al) (probeWord : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, al ≤ L.run.refAct z l s)
    (probeRest : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, Bc ≤ L.run.refOtherInput z c l s)
    (probeLoad : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p0 U, L.run.refOtherLoad z c s ≤ Sc)
    (contextStart : ∀ z ∈ L.run.good, zc ≤ L.run.refAct z c p0)
    (contextRise : zc ≤ max (L.run.data.toPhysicalBrownianData.data.transform.ψ (wc * al + Bc) /
      (L.run.data.toPhysicalBrownianData.data.transform.ψ (wc * al + Bc) + Sc) -
        L.run.data.toPhysicalBrownianData.data.activity.g) 0)
    (taskRoute : ∀ z ∈ L.run.good, ∀ s ∈ Ioc p U, wT ≤ L.run.refCoordinate z (.inl (o, c)) s)
    (oldSide : ∀ z ∈ L.run.good, LinkedWindow L.run z o c p U wT
      (referenceActivity L.run.data.toPhysicalBrownianData.data.activity.ν
        (max (L.run.data.toPhysicalBrownianData.data.transform.ψ (wc * al + Bc) /
          (L.run.data.toPhysicalBrownianData.data.transform.ψ (wc * al + Bc) + Sc) -
            L.run.data.toPhysicalBrownianData.data.activity.g) 0) zc (p - p0)))
    (oldRelease : ∀ z ∈ L.run.good,
      p ≤ (L.run.schedule z).release k ∧ (L.run.schedule z).release k ≤ U)
    (noListStart : ∀ z ∈ Nl.run.good, Nl.run.refCoordinate z (.inl (c, l)) 0 ≤ w0')
    (hF' : 0 ≤ F') (noListBudget : ∀ z ∈ Nl.run.good, ∀ s ∈ Icc 0 b',
      Nl.run.refDrift z s (.inl (c, l)) ≤ F')
    (hwc' : 0 ≤ wc') (noListMargin : w0' + F' * b' ≤ wc')
    (noProbeWord : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refAct z l s ≤ Al)
    (noProbeRest : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Nl.run.refOtherInput z c l s ≤ Bc')
    (hSc' : 0 < Sc')
    (noProbeLoad : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b', Sc' ≤ Nl.run.refOtherLoad z c s)
    (noContextStart : ∀ z ∈ Nl.run.good, Nl.run.refAct z c a' ≤ zc')
    (noTaskRoute : ∀ z ∈ Nl.run.good, ∀ s ∈ Ioc a' b',
      Nl.run.refCoordinate z (.inl (o, c)) s ≤ wT')
    (noOldSide : ∀ z ∈ Nl.run.good, LinkedExclusion Nl.run z o c a' b' wT'
      (max zc' (max (Nl.run.data.toPhysicalBrownianData.data.transform.ψ (wc' * Al + Bc') /
        (Nl.run.data.toPhysicalBrownianData.data.transform.ψ (wc' * Al + Bc') + Sc') -
          Nl.run.data.toPhysicalBrownianData.data.activity.g) 0))) :
    1 - L.run.control.failure - Nl.run.control.failure ≤
      L.run.data.μ.real {z | nativeRecall L.run o p U z} -
        Nl.run.data.μ.real {z | nativeRecall Nl.run o a' b' z} :=
  result_04_23_clause_2_general L.toNoise Nl.toNoise l c o k q e h g hp00 hp0p hUH hs listStart
    opposing presence hxc contextActive linkCap hwp0 hwp hEs prediction hmm gain F1 listRetention
    hwc listMargin hal probeWord probeRest probeLoad contextStart contextRise taskRoute oldSide
    oldRelease noListStart hF' noListBudget hwc' noListMargin noProbeWord noProbeRest hSc'
    noProbeLoad noContextStart noTaskRoute noOldSide

/-- 04.33 clause 8 (TC13, paragraph 7); ORDER O05. Admission-and-adapter: S and Cc, the stop and
continue protocols' admitted applications, each with a continuing-learning reference (writers
and III continue) and its own corridor control; the attention read's regularity is the
admission's. Own conditions, each a reference conclusion's signed margin over its 02.20
allowance on the continue branch's corridor event: the wrong answer's activity contrast over the
right one, and its cue-link contrast, each increase from s to t in [0,H] by more than 4E
(leadMargins); the continue branch's answer window for the wrong answer and the stop branch's
for the right one (LearningTargetWindow, any read), slots released inside them; the wrong
thought's reference attention score below the attention bar minus the score error from finish
through H (returnsEnd); wrong and right distinct. Supplied step: none. Conclusion: on the
continue branch's one corridor event, with probability at least 1-eps_c, both leads increase,
the first answer is the wrong one in its window, every later focus on it after finish is
excluded and its pulse is zero from finish+ρ through H; stopping answers right with probability
at least 1-eps_s, continuing at most eps_c, and the paired accuracy loss is at least
1-eps_s-eps_c. -/
@[clause "04.33" 8]
theorem result_04_33_clause_8 (S Cc : AdmittedLearning Ω N n T Λ J)
    (wrong right cue : Fin N) (hne : wrong ≠ right) (ks kc : ℕ)
    {s t ps Us pc Uc finish : ℝ} (hs : s ∈ Icc 0 (Cc.run.horizon : ℝ))
    (ht : t ∈ Icc 0 (Cc.run.horizon : ℝ))
    (leadMargins : ∀ z ∈ Cc.run.good,
      4 * Cc.run.control.error < (Cc.run.refAct z wrong t - Cc.run.refAct z right t) -
        (Cc.run.refAct z wrong s - Cc.run.refAct z right s) ∧
      4 * Cc.run.control.error <
        (Cc.run.refCoordinate z (.inl (wrong, cue)) t -
          Cc.run.refCoordinate z (.inl (right, cue)) t) -
        (Cc.run.refCoordinate z (.inl (wrong, cue)) s -
          Cc.run.refCoordinate z (.inl (right, cue)) s))
    (contAnswer : ∀ z ∈ Cc.run.good, LearningTargetWindow Cc.run z wrong pc Uc)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc)
    (stopAnswer : ∀ z ∈ S.run.good, LearningTargetWindow S.run z right ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (returnsEnd : ∀ z ∈ Cc.run.good, ∀ u ∈ Icc finish (Cc.run.horizon : ℝ),
      Cc.run.refAttention z wrong u < Cc.run.data.reads.attentionBar -
        Cc.run.control.scoreError _ Cc.experiment.admission.attention_lipschitz) :
    1 - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      Cc.run.coordinate z (.inr (.inl wrong)) s - Cc.run.coordinate z (.inr (.inl right)) s <
        Cc.run.coordinate z (.inr (.inl wrong)) t - Cc.run.coordinate z (.inr (.inl right)) t ∧
      Cc.run.coordinate z (.inl (wrong, cue)) s - Cc.run.coordinate z (.inl (right, cue)) s <
        Cc.run.coordinate z (.inl (wrong, cue)) t - Cc.run.coordinate z (.inl (right, cue)) t ∧
      z ∈ Cc.run.act kc wrong pc Uc ∧
      (∀ j u, finish ≤ u → ((Cc.run.focus z).search j).event ≠ some (u, wrong)) ∧
      ∀ u ∈ Icc 0 (Cc.run.horizon : ℝ), finish + Cc.run.data.pause true ≤ u →
        (Cc.run.data.toPhysicalBrownianData.globalData z).pulse u wrong = 0} ∧
    1 - S.run.control.failure ≤ S.run.data.μ.real (S.run.act ks right ps Us) ∧
    Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl right} ≤ Cc.run.control.failure ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl right} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl right} :=
  result_04_33_clause_8_general S.toNoise Cc.toNoise wrong right cue hne ks kc hs ht leadMargins
    contAnswer contRelease stopAnswer stopRelease returnsEnd

/-- 04.33 clause 7 (TC11); ORDER O05. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control; β in (0,1) is the admission's. Own
conditions, on the reference of every draw of the corridor event, throughout the post-drop
interval [s0,s1] in [0,H]: receiver i's drive at most e_cut (driveCap), its activity in [x-,x+],
cue j's presence in [C-,C+] (C-≥0), the link W_ij at least W-, the full prediction Σ_l W_il x_l
at least I_pred, the rest of the raw input (residue and every relation) at most I_rest, the rest
of the pool at least P-, the gain at least m->0; a target cap 0≤T_cut<x- with g+T_cut<1,
ψ(e_cut+I_rest)≤(g+T_cut)/(1-g-T_cut)P-, e_cut<I_pred and
Δ_W=(1-β)C-(I_pred-e_cut)-βx+(C+-W-)_+>0; and the net-decrease margins
(x--T_cut)(1-e^{-ν(s1-s0)})>2E and m-Δ_W(s1-s0)>2E. Supplied step: none. Conclusion: on the
reference both systematic rates are negative throughout: I's drift at most -ν(x--T_cut) and II's
at most -m-Δ_W; and with probability at least 1-eps the actual activity and link both decrease
from s0 to s1. A falling value enters only through the drive; no extra loss term is used. -/
@[clause "04.33" 7]
theorem result_04_33_clause_7 (C : AdmittedLearning Ω N n T Λ J) (i j : Fin N)
    {s0 s1 ecut Ipred Irest Pm Tcut xm xp Cm Cp Wm mm : ℝ}
    (h0 : 0 ≤ s0) (h01 : s0 ≤ s1) (h1 : s1 ≤ C.run.horizon)
    (driveCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, C.run.refDrive z i s ≤ ecut)
    (activityBand : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      xm ≤ C.run.refAct z i s ∧ C.run.refAct z i s ≤ xp)
    (presenceBand : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      Cm ≤ C.run.refPresence z j s ∧ C.run.refPresence z j s ≤ Cp) (hCm : 0 ≤ Cm)
    (linkFloor : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Wm ≤ C.run.refCoordinate z (.inl (i, j)) s)
    (prediction : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Ipred ≤ C.run.refPrediction z i s)
    (rest : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, C.run.refNondrive z i s ≤ Irest)
    (load : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, Pm ≤ C.run.refOtherLoad z i s)
    (hT0 : 0 ≤ Tcut) (hTx : Tcut < xm)
    (hgT : C.run.data.toPhysicalBrownianData.data.activity.g + Tcut < 1)
    (TC11target : C.run.data.toPhysicalBrownianData.data.transform.ψ (ecut + Irest) ≤
      (C.run.data.toPhysicalBrownianData.data.activity.g + Tcut) /
        (1 - (C.run.data.toPhysicalBrownianData.data.activity.g + Tcut)) * Pm)
    (hcut : ecut < Ipred)
    (TC11link : 0 < (1 - C.run.data.toPhysicalBrownianData.data.β) * Cm * (Ipred - ecut) -
      C.run.data.toPhysicalBrownianData.data.β * xp * max (Cp - Wm) 0)
    (hmm : 0 < mm) (gain : ∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1, mm ≤ C.run.refGain z s)
    (activityMargin : 2 * C.run.control.error < (xm - Tcut) *
      (1 - Real.exp (-C.run.data.toPhysicalBrownianData.data.activity.ν * (s1 - s0))))
    (linkMargin : 2 * C.run.control.error <
      mm * ((1 - C.run.data.toPhysicalBrownianData.data.β) * Cm * (Ipred - ecut) -
        C.run.data.toPhysicalBrownianData.data.β * xp * max (Cp - Wm) 0) * (s1 - s0)) :
    (∀ z ∈ C.run.good, ∀ s ∈ Icc s0 s1,
      C.run.refDrift z s (.inr (.inl i)) ≤
        -(C.run.data.toPhysicalBrownianData.data.activity.ν * (xm - Tcut)) ∧
      C.run.refDrift z s (.inl (i, j)) ≤
        -(mm * ((1 - C.run.data.toPhysicalBrownianData.data.β) * Cm * (Ipred - ecut) -
          C.run.data.toPhysicalBrownianData.data.β * xp * max (Cp - Wm) 0))) ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inr (.inl i)) s1 < C.run.coordinate z (.inr (.inl i)) s0 ∧
      C.run.coordinate z (.inl (i, j)) s1 < C.run.coordinate z (.inl (i, j)) s0} :=
  result_04_33_clause_7_general C.toNoise i j h0 h01 h1 driveCap activityBand presenceBand hCm
    linkFloor prediction rest load hT0 hTx hgT TC11target hcut TC11link hmm gain activityMargin
    linkMargin

/-- 04.24 clause 6 (P7); ORDER O12 (repairs O07). Admission-and-adapter: C, an admitted application
with a continuing-learning reference and its corridor control. Own conditions: the relation (i,j)
and (N) along the actual run of every draw of the corridor event through [0,H]: its actual loss
rate A=M[(1-β)c_j x_j+βx_i] at least A->0 and its actual forcing F=Mc_j[(1-β)(e_i-S_ij)+βx_i] at
most F+≥0. Supplied step: none; II is the forcing minus the loss times the relation, and on the
corridor event the relation's noise stays within its raw allowance b_W. Conclusion: with
probability at least 1-eps, at every t in [0,H] the actual relation is at most
max{W(0),0}e^{-A-t}+(F+/A-)(1-e^{-A-t})+2b_W, hence at most max{W(0),F+/A-}+2b_W, W(0) its actual
start: a ceiling on the selected relation; neither unlimited growth nor growth from coactivity
alone follows. The first form takes max{W(0),0}: with W(0) as printed it fails when W(0)<0 (with
F=0 and A>A-, W(t)=W(0)e^{-At} lies above W(0)e^{-A-t}); the second form is the Claim's. -/
@[clause "04.24" 6]
theorem result_04_24_clause_6 (C : AdmittedLearning Ω N n T Λ J) (i j : Fin N)
    {Am Fp : ℝ} (hAm : 0 < Am) (hFp : 0 ≤ Fp)
    (Nloss : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      Am ≤ actualLoss (C.run.data.toPhysicalBrownianData.globalData z) i j s)
    (Nforcing : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualForcing (C.run.data.toPhysicalBrownianData.globalData z) i j s ≤ Fp) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inl (i, j)) t ≤
        max (C.run.coordinate z (.inl (i, j)) 0) 0 * Real.exp (-Am * t) +
          Fp / Am * (1 - Real.exp (-Am * t)) + 2 * C.run.noiseAllowance (.inl (i, j)) ∧
      C.run.coordinate z (.inl (i, j)) t ≤
        max (C.run.coordinate z (.inl (i, j)) 0) (Fp / Am) +
          2 * C.run.noiseAllowance (.inl (i, j))} :=
  result_04_24_clause_6_general C.toNoise i j hAm hFp Nloss Nforcing

/-- 04.28 clause 4 (B6)-(B7); ORDER O05. Admission-and-adapter: C, the continuing protocol's
admitted application with a continuing-learning reference and its corridor control. Own
conditions, on the reference of every draw of the corridor event: the correct answer and its
cue; (B7) over the support interval [h0,h1] the correct route's forcing at least fr≥0 and its
loss rate at most ar>0, from a link at least wr0≥0, then complete drift at least -Fret, Fret≥0,
until the deadline U; (B6) at the read the cue at least acue on (p,U] and the dominance
certificate for the correct answer at link level wr and cue level acue (LinkedWindow, any read:
its pool share over the bound on the rest, which includes the wrong route's input, keeps it
above the bar plus the error by U, every rival held below), the answer slot released in [p,U],
with wr≤wr0 e^{-ar(h1-h0)}+(fr/ar)(1-e^{-ar(h1-h0)})-Fret(U-h1). Supplied step: none; the (E)
lower bound is derived. Conclusion: with probability at least 1-eps the answer slot's act is the
correct answer in [p,U], even after continued wrong-route binding: protection by support large
enough relative to the competing load. -/
@[clause "04.28" 4]
theorem result_04_28_clause_4 (C : AdmittedLearning Ω N n T Λ J) (k : ℕ)
    (correct cue : Fin N) {h0 h1 p U fr ar wr0 Fret wr acue : ℝ}
    (hh0 : 0 ≤ h0) (hh : h0 ≤ h1) (hhp : h1 ≤ p) (hUH : U ≤ C.run.horizon)
    (hfr : 0 ≤ fr) (har : 0 < ar) (hwr0 : 0 ≤ wr0)
    (supportStart : ∀ z ∈ C.run.good, wr0 ≤ C.run.refCoordinate z (.inl (correct, cue)) h0)
    (B7forcing : ∀ z ∈ C.run.good, ∀ s ∈ Icc h0 h1, fr ≤ C.run.refForcing z correct cue s)
    (B7loss : ∀ z ∈ C.run.good, ∀ s ∈ Icc h0 h1, C.run.refLoss z correct cue s ≤ ar)
    (hFret : 0 ≤ Fret) (retention : ∀ z ∈ C.run.good, ∀ s ∈ Icc h1 U,
      -Fret ≤ C.run.refDrift z s (.inl (correct, cue)))
    (cueRead : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, acue ≤ C.run.refAct z cue s)
    (B6 : ∀ z ∈ C.run.good, LinkedWindow C.run z correct cue p U wr acue)
    (answerRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (B7 : wr ≤ wr0 * Real.exp (-ar * (h1 - h0)) + fr / ar * (1 - Real.exp (-ar * (h1 - h0))) -
      Fret * (U - h1)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k correct p U) :=
  result_04_28_clause_4_general C.toNoise k correct cue hh0 hh hhp hUH hfr har hwr0 supportStart
    B7forcing B7loss hFret retention cueRead B6 answerRelease B7

/-- 04.28 clause 1 (B1)–(B5); ORDER O08. Admission-and-adapter: S and Cc, the stop and continue
protocols' admitted applications on one paired draw (the same probability), each with a
continuing-learning reference and its own corridor control; β in (0,1) is the admission's. Own
conditions, on each reference over each corridor event: the correct answer, the wrong early
leader (distinct), the question cue and the correct route's support cue. Continuing: (B1)–(B2)
over the extra examination [e0,e1] the cue's presence in [pm,pp], the leader's activity at least
bm≥0, W_bc at most wp with 0≤wp<pm, the leader's prediction error at least -Es, gain at least mm
and the binding margin, from W_bc(e0)≥w0, then drift at least -Fc to the read end Uc, so that
(B3) wH is at most the derived link; the correct route from at least r0 with an integrated
support change of at least Gc to Uc, a gain when Gc>0; at the read the cue at least ac and the
wrong answer's certificate at levels wH, ac (LinkedWindow), slot kc released in [pc,Uc].
Stopping: W_bc(0)≤w0' with drift at most Fs on [0,Us] and w0'+Fs Us≤wL; the correct route from
at most r0' with an integrated change of at most Gs to Us; the correct answer's target window
(B4), slot ks released in [ps,Us]. The retained-or-increased subclass with both endpoint errors,
crediting the continuation's support gain from the same initial mind: r0'+Gs+E_s≤r0+Gc-E_c.
Supplied step: none. Conclusion: continuing, with probability at least 1-eps_c the wrong link at
Uc is at least wH-E and the correct route at least r0+Gc-E while the answer is wrong; stopping,
with probability at least 1-eps_s the wrong link is at most wL+E, the correct route at most
r0'+Gs+E and the answer correct; the correct-answer probability falls by at least 1-eps_s-eps_c;
and with probability at least 1-eps_s-eps_c the actual correct support after continuing is at
least its value after stopping: the loss comes with correct support retained or increased. -/
@[clause "04.28" 1]
theorem result_04_28_clause_1 (S Cc : AdmittedLearning Ω N n T Λ J) (ks kc : ℕ)
    (correct wrong cue support : Fin N) (hne : wrong ≠ correct)
    {e0 e1 pc Uc ps Us w0 w0' pm pp bm wp Es mm Fc Fs wH wL ac r0 r0' Gc Gs : ℝ}
    (he0 : 0 ≤ e0) (he : e0 ≤ e1) (hep : e1 ≤ pc) (hUc : Uc ≤ Cc.run.horizon)
    (contStart : ∀ z ∈ Cc.run.good, w0 ≤ Cc.run.refCoordinate z (.inl (wrong, cue)) e0)
    (B1presence : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1,
      pm ≤ Cc.run.refPresence z cue s ∧ Cc.run.refPresence z cue s ≤ pp)
    (hbm : 0 ≤ bm) (B1leader : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, bm ≤ Cc.run.refAct z wrong s)
    (B1cap : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1,
      Cc.run.refCoordinate z (.inl (wrong, cue)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (B1error : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, -Es ≤ Cc.run.refError z wrong s)
    (hmm : 0 ≤ mm) (B1gain : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e0 e1, mm ≤ Cc.run.refGain z s)
    (B2 : 0 ≤ Cc.run.data.toPhysicalBrownianData.data.β * bm * (pm - wp) -
      (1 - Cc.run.data.toPhysicalBrownianData.data.β) * pp * Es)
    (hFc : 0 ≤ Fc) (contRetention : ∀ z ∈ Cc.run.good, ∀ s ∈ Icc e1 Uc,
      -Fc ≤ Cc.run.refDrift z s (.inl (wrong, cue)))
    (B3cont : wH ≤ w0 + mm * (Cc.run.data.toPhysicalBrownianData.data.β * bm *
      (pm - wp) - (1 - Cc.run.data.toPhysicalBrownianData.data.β) * pp * Es) * (e1 - e0) -
        Fc * (Uc - e1))
    (stopStart : ∀ z ∈ S.run.good, S.run.refCoordinate z (.inl (wrong, cue)) 0 ≤ w0')
    (hFs : 0 ≤ Fs) (stopBudget : ∀ z ∈ S.run.good, ∀ s ∈ Icc 0 Us,
      S.run.refDrift z s (.inl (wrong, cue)) ≤ Fs)
    (hUs : Us ≤ S.run.horizon) (B3stop : w0' + Fs * Us ≤ wL)
    (contSupport : ∀ z ∈ Cc.run.good, r0 ≤ Cc.run.refCoordinate z (.inl (correct, support)) 0)
    (contSupportGain : ∀ z ∈ Cc.run.good,
      Cc.run.refCoordinate z (.inl (correct, support)) 0 + Gc ≤
        Cc.run.refCoordinate z (.inl (correct, support)) Uc)
    (stopSupport : ∀ z ∈ S.run.good, S.run.refCoordinate z (.inl (correct, support)) 0 ≤ r0')
    (stopSupportGain : ∀ z ∈ S.run.good,
      S.run.refCoordinate z (.inl (correct, support)) Us ≤
        S.run.refCoordinate z (.inl (correct, support)) 0 + Gs)
    (contCue : ∀ z ∈ Cc.run.good, ∀ s ∈ Ioc pc Uc, ac ≤ Cc.run.refAct z cue s)
    (contB4 : ∀ z ∈ Cc.run.good, LinkedWindow Cc.run z wrong cue pc Uc wH ac)
    (contRelease : ∀ z ∈ Cc.run.good,
      pc ≤ (Cc.run.schedule z).release kc ∧ (Cc.run.schedule z).release kc ≤ Uc)
    (stopB4 : ∀ z ∈ S.run.good, LearningTargetWindow S.run z correct ps Us)
    (stopRelease : ∀ z ∈ S.run.good,
      ps ≤ (S.run.schedule z).release ks ∧ (S.run.schedule z).release ks ≤ Us)
    (paired : S.run.data.μ = Cc.run.data.μ)
    (retainedSupport : r0' + Gs + S.run.control.error ≤ r0 + Gc - Cc.run.control.error) :
    1 - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      wH - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (wrong, cue)) Uc ∧
      r0 + Gc - Cc.run.control.error ≤ Cc.run.coordinate z (.inl (correct, support)) Uc ∧
      z ∈ Cc.run.act kc wrong pc Uc} ∧
    1 - S.run.control.failure ≤ S.run.data.μ.real {z |
      S.run.coordinate z (.inl (wrong, cue)) Us ≤ wL + S.run.control.error ∧
      S.run.coordinate z (.inl (correct, support)) Us ≤ r0' + Gs + S.run.control.error ∧
      z ∈ S.run.act ks correct ps Us} ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤
      S.run.data.μ.real {z | (S.run.record ks z).2 = .inl correct} -
        Cc.run.data.μ.real {z | (Cc.run.record kc z).2 = .inl correct} ∧
    1 - S.run.control.failure - Cc.run.control.failure ≤ Cc.run.data.μ.real {z |
      S.run.coordinate z (.inl (correct, support)) Us ≤
        Cc.run.coordinate z (.inl (correct, support)) Uc} :=
  result_04_28_clause_1_general S.toNoise Cc.toNoise ks kc correct wrong cue support hne he0 he
    hep hUc contStart B1presence hbm B1leader B1cap hwp0 hwp hEs B1error hmm B1gain B2 hFc
    contRetention B3cont stopStart hFs stopBudget hUs B3stop contSupport contSupportGain
    stopSupport stopSupportGain contCue contB4 contRelease stopB4 stopRelease paired
    retainedSupport

/-- 04.26 clause 5 (R7); ORDER O12 (repairs O07). Admission-and-adapter: C, an admitted application
with a continuing-learning reference and its corridor control. Own conditions, along the actual
run of every draw of the corridor event: content i; from the pulse expiry tq≥0 through H its
complete actual off-pulse target at most T_off (relation and residue contributions included); its
actual activity at tq at most x+, x+ above the awareness bar α; (R7): T_off+4b_x<α and
s_fall>(1/ν)log((x+-T_off)/(α-T_off-4b_x)), b_x the raw allowance of i's activity coordinate.
Supplied step: none; the actual off-pulse envelope e^{-νs}x++T_off(1-e^{-νs})+2b_x, within the
Claim's 4b_x, is derived from reflected I with the floor push kept. Conclusion: with probability
at least 1-eps the actual activity of i is below the awareness bar at every time of [tq+s_fall,H]:
once returns have stopped, awareness is lost too, over the certified interval. -/
@[clause "04.26" 5]
theorem result_04_26_clause_5 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    {tq sfall Toff xp : ℝ} (htq : 0 ≤ tq)
    (offTarget : ∀ z ∈ C.run.good, ∀ s ∈ Ioc tq (C.run.horizon : ℝ), C.run.actTarget z i s ≤ Toff)
    (activityCap : ∀ z ∈ C.run.good, C.run.coordinate z (.inr (.inl i)) tq ≤ xp)
    (hx : C.run.data.reads.awarenessBar < xp)
    (R7margin : Toff + 4 * C.run.noiseAllowance (.inr (.inl i)) < C.run.data.reads.awarenessBar)
    (R7fall : 1 / C.run.data.toPhysicalBrownianData.data.activity.ν *
      Real.log ((xp - Toff) / (C.run.data.reads.awarenessBar - Toff -
        4 * C.run.noiseAllowance (.inr (.inl i)))) < sfall) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc (tq + sfall) (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) t < C.run.data.reads.awarenessBar} :=
  result_04_26_clause_5_general C.toNoise i htq offTarget activityCap hx R7margin R7fall

/-- 04.32 clause 1 (C7)-(C9), (C11); ORDER O05. Admission-and-adapter: C, the admitted experiment as
one continuous run with a continuing-learning reference (writers and III continue) and its
corridor control. Own conditions: the high-value-distractor group and the no-distractor group of
test trials (m,r≥1), each with its slots, correct outputs, onsets, retained subset and common
response bounds; the lab's rule: the retained subset is the correct trials, then those within
three standard deviations of the group mean (highRule, neutralRule); for every trial, on the
reference of every draw of the corridor event, (C7)-(C8) a delayed response window from onset+a
with lower bound onset+R- and deadline onset+R+ for its correct output (target and start bounds
of the winner from both sides and of every rival, any read), its slot released inside it; (C9)
d=R_H- - R_N+>0. Supplied step: none; the retained groups' nonemptiness is derived (the rule
never empties a nonempty group). Conclusion: d>0 and, with probability at least 1-eps, both
retained groups are nonempty and their actual mean response times differ by at least d: a
formerly paying distractor delays the correct answer. -/
@[clause "04.32" 1]
theorem result_04_32_clause_1 (C : AdmittedLearning Ω N n T Λ J) {m r : ℕ}
    (high : RetainedTrials C.run m) (neutral : RetainedTrials C.run r) (hm : 0 < m) (hr : 0 < r)
    {a : ℝ}
    (highRule : ∀ z, high.selected z = sdRetained (high.time z) (high.correctTrials z))
    (neutralRule : ∀ z, neutral.selected z = sdRetained (neutral.time z) (neutral.correctTrials z))
    (highC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (high.correct q)
      (high.onset q + a) (high.onset q + high.lower) (high.onset q + high.upper))
    (highRelease : ∀ z ∈ C.run.good, ∀ q,
      high.onset q + a ≤ (C.run.schedule z).release (high.slot q) ∧
        (C.run.schedule z).release (high.slot q) ≤ high.onset q + high.upper)
    (neutralC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (neutral.correct q)
      (neutral.onset q + a) (neutral.onset q + neutral.lower) (neutral.onset q + neutral.upper))
    (neutralRelease : ∀ z ∈ C.run.good, ∀ q,
      neutral.onset q + a ≤ (C.run.schedule z).release (neutral.slot q) ∧
        (C.run.schedule z).release (neutral.slot q) ≤ neutral.onset q + neutral.upper)
    (C9 : 0 < high.lower - neutral.upper) :
    0 < high.lower - neutral.upper ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty ∧
      high.lower - neutral.upper ≤ high.mean z - neutral.mean z} :=
  result_04_32_clause_1_general C.toNoise high neutral hm hr highRule neutralRule highC8
    highRelease neutralC8 neutralRelease C9

/-- 04.32 clause 4 (C10)-(C11); ORDER O05. Admission-and-adapter: C, the admitted experiment as one
continuous run with a continuing-learning reference and its corridor control. Own conditions:
the two groups of test trials (m,r≥1) under the lab's rule (correct trials, then three standard
deviations; highRule, neutralRule); every trial's delayed response window (C7)-(C8) on the
reference of every draw of the corridor event, slot released inside it; the deadline H≥0 with
every retained time in [0,H] on every history (deadline); (C9) d>0 and (C10) eps<d/(H+d); the
both-nonempty event Q measurable and the scored mean difference integrable under the conditional
law given Q (hQ, scoredMeans). Supplied step: none; Q's positive mass and the groups'
calibration are derived. Conclusion: d(1-eps)-H eps>0 and the conditional expected difference of
the retained means given Q is at least d(1-eps)-H eps; no equal-error or favourable-removal
assumption enters. -/
@[clause "04.32" 4]
theorem result_04_32_clause_4 (C : AdmittedLearning Ω N n T Λ J) {m r : ℕ}
    (high : RetainedTrials C.run m) (neutral : RetainedTrials C.run r) (hm : 0 < m) (hr : 0 < r)
    {a H : ℝ} (hH : 0 ≤ H)
    (highRule : ∀ z, high.selected z = sdRetained (high.time z) (high.correctTrials z))
    (neutralRule : ∀ z, neutral.selected z = sdRetained (neutral.time z) (neutral.correctTrials z))
    (highC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (high.correct q)
      (high.onset q + a) (high.onset q + high.lower) (high.onset q + high.upper))
    (highRelease : ∀ z ∈ C.run.good, ∀ q,
      high.onset q + a ≤ (C.run.schedule z).release (high.slot q) ∧
        (C.run.schedule z).release (high.slot q) ≤ high.onset q + high.upper)
    (neutralC8 : ∀ z ∈ C.run.good, ∀ q, LearningDelayedWindow C.run z (neutral.correct q)
      (neutral.onset q + a) (neutral.onset q + neutral.lower) (neutral.onset q + neutral.upper))
    (neutralRelease : ∀ z ∈ C.run.good, ∀ q,
      neutral.onset q + a ≤ (C.run.schedule z).release (neutral.slot q) ∧
        (C.run.schedule z).release (neutral.slot q) ≤ neutral.onset q + neutral.upper)
    (deadline : ∀ z, (∀ q ∈ high.selected z, high.time z q ∈ Icc 0 H) ∧
      (∀ q ∈ neutral.selected z, neutral.time z q ∈ Icc 0 H))
    (C9 : 0 < high.lower - neutral.upper)
    (C10 : C.run.control.failure < (high.lower - neutral.upper) /
      (H + (high.lower - neutral.upper)))
    (hQ : MeasurableSet {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (scoredMeans : Integrable (fun z ↦ high.mean z - neutral.mean z)
      (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})) :
    0 < (high.lower - neutral.upper) * (1 - C.run.control.failure) - H * C.run.control.failure ∧
    (high.lower - neutral.upper) * (1 - C.run.control.failure) - H * C.run.control.failure ≤
      ∫ z, high.mean z - neutral.mean z ∂
        (cond C.run.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}) :=
  result_04_32_clause_4_general C.toNoise high neutral hm hr hH highRule neutralRule highC8
    highRelease neutralC8 neutralRelease deadline C9 C10 hQ scoredMeans

/-- 04.32 clause 3 (C5)-(C6); ORDER O05. Admission-and-adapter: C, the admitted experiment as one
continuous run with a continuing-learning reference and its corridor control; the attention
read's regularity is the admission's. Own conditions: a finite family of trials, each with its
focus slot, proposed first winner (the formerly high-value colour in distractor trials, the
target otherwise) and window from onset p through the earliest time L to the latest U; (C5) for
every trial on the reference of every draw of the corridor event a first-focus target window
(FocusTargetWindow, any reads): the winner's target and start take it to both bars plus their
errors by U and, under its upper held curve, keep it unqualified before L, while every other
content stays unqualified through U; (C6) each focus slot released inside [p,U] (onsetSearch).
Supplied step: none. Conclusion: with probability at least 1-eps, in every trial at once the
focus search selects its proposed winner first, at a time in [L,U]: the distractor takes the
first examination. -/
@[clause "04.32" 3]
theorem result_04_32_clause_3 (C : AdmittedLearning Ω N n T Λ J) {m : ℕ}
    (slot : Fin m → ℕ) (winner : Fin m → Fin N) (p L U : Fin m → ℝ)
    (C5 : ∀ z ∈ C.run.good, ∀ q, FocusTargetWindow C.run C.experiment.admission.attention_lipschitz
      z (winner q) (p q) (L q) (U q))
    (onsetSearch : ∀ z ∈ C.run.good, ∀ q,
      p q ≤ (C.run.focus z).release (slot q) ∧ (C.run.focus z).release (slot q) ≤ U q) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ q, ∃ t,
      ((C.run.focus z).search (slot q)).event = some (t, winner q) ∧ t ∈ Icc (L q) (U q)} :=
  result_04_32_clause_3_general C.toNoise slot winner p L U C5 onsetSearch

/-- 04.22 clause 3 (T2)–(T4); ORDER O07. Admission-and-adapter: B30 and B10, the thirty- and
ten-second branches' admitted applications on one paired draw (the same probability), each with
a continuing-learning reference (feedback, retention, III and every writer continue) and its own
corridor control; β in (0,1) and nonnegative loss rates are the admission's. Own conditions, on
each reference over each corridor event, for the word w, its definition cue c and the state
report t (w≠t). (T2) the long branch's extra trying from e 0 (the shared ten-second mark) to e
q: q useful intervals [e(m+1)-h m, e(m+1)] in [0,H] with the cue's presence in [pm,pp] (pm≥0),
the word unreturned with prediction above its drive by sm≥0, W_wc nonnegative, the word's
activity at most a0, gain at least mm, (1-β)pm sm-βa0pp≥0, each preceded by a rise of at most g
m (B_extra), with Δ0=mm d Σh-Σg≥0; the common first phase: W_wc^30(e 0)≤W_wc^10(e 0). (T3) the
feedback phases aligned by phase age from e 0 (short) and e q (long), over [0,L] with e q+L
within both horizons: the short branch's damping ∫A10≤A, the mismatch ∫|F10-F30-(A10-A30)W30|≤B,
and the short branch's unmatched segment W^10(e q+L)≥W^10(e 0+L)-Boff. (T4) absolute enclosures,
feedback free to raise either link: the long link at most its value at e q plus G30 on (p,U],
from W^30(e 0)≤w0'; the short link at least its value at e 0 plus G10 on (p',U'], from W^10(e
0)≥w0; at retest the long branch's cue at most AF, the word's failure certificate
(LinkedExclusion, wF, AF) and the state report's target window, slot k30 released in [p,U]; the
short branch's cue at least aS and the word's success certificate (LinkedWindow, wS, aS), slot
k10 released in [p',U']; w0'-mm d Σh+Σg+G30≤wF and wS≤w0+G10. Supplied step: none; the paired
difference dΔ=-A10Δ+R_Δ is integrated. Conclusion: with probability at least 1-eps30 the long
branch reports the state again at retest and the word has no act there; the short branch's
retest act is the state report with probability at most eps10; recurrence is more probable after
the longer assignment by at least 1-eps30-eps10; and (T3) with probability at least
1-eps10-eps30 the actual links at the common retest time e q+L differ by at least
e^{-A}Δ0-B-Boff-E10-E30. -/
@[clause "04.22" 3]
theorem result_04_22_clause_3 (B30 B10 : AdmittedLearning Ω N n T Λ J)
    (word cue state : Fin N) (hne : word ≠ state) (k30 k10 q : ℕ) (e h g : ℕ → ℝ)
    {p U p' U' L A B Boff w0 w0' pm pp sm a0 mm G30 G10 wF wS AF aS : ℝ}
    (hs : ∀ m < q, 0 ≤ e (m + 1) - h m ∧ 0 ≤ h m ∧ e (m + 1) ≤ B30.run.horizon)
    (T2gaps : ∀ z ∈ B30.run.good, ∀ m < q,
      B30.run.refCoordinate z (.inl (word, cue)) (e (m + 1) - h m) ≤
        B30.run.refCoordinate z (.inl (word, cue)) (e m) + g m)
    (T2presence : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      pm ≤ B30.run.refPresence z cue s ∧ B30.run.refPresence z cue s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (T2unreturned : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      B30.run.refError z word s ≤ -sm)
    (T2sign : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      0 ≤ B30.run.refCoordinate z (.inl (word, cue)) s)
    (T2word : ∀ z ∈ B30.run.good, ∀ m < q, ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)),
      B30.run.refAct z word s ≤ a0)
    (hmm : 0 ≤ mm) (T2gain : ∀ z ∈ B30.run.good, ∀ m < q,
      ∀ s ∈ Icc (e (m + 1) - h m) (e (m + 1)), mm ≤ B30.run.refGain z s)
    (T2 : 0 ≤ (1 - B30.run.data.toPhysicalBrownianData.data.β) * pm * sm -
      B30.run.data.toPhysicalBrownianData.data.β * a0 * pp)
    (T2loss : ∑ m ∈ Finset.range q, g m ≤ mm * ((1 - B30.run.data.toPhysicalBrownianData.data.β) *
      pm * sm - B30.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m)
    (paired : B10.run.data.μ = B30.run.data.μ)
    (common : ∀ z ∈ B30.run.good, z ∈ B10.run.good →
      B30.run.refCoordinate z (.inl (word, cue)) (e 0) ≤
        B10.run.refCoordinate z (.inl (word, cue)) (e 0))
    (he0 : 0 ≤ e 0) (heq : e 0 ≤ e q) (hL : 0 ≤ L) (hT30 : e q + L ≤ B30.run.horizon)
    (hT10 : e q + L ≤ B10.run.horizon)
    (T3damping : ∀ z ∈ B10.run.good,
      ∫ u in (0:ℝ)..L, B10.run.refLoss z word cue (u + e 0) ≤ A)
    (T3mismatch : ∀ z ∈ B10.run.good, z ∈ B30.run.good →
      ∫ u in (0:ℝ)..L, |pairedMismatch B10.run B30.run z word cue (e 0) (e q) u| ≤ B)
    (T3offset : ∀ z ∈ B10.run.good, B10.run.refCoordinate z (.inl (word, cue)) (e 0 + L) - Boff ≤
      B10.run.refCoordinate z (.inl (word, cue)) (e q + L))
    (longStart : ∀ z ∈ B30.run.good, B30.run.refCoordinate z (.inl (word, cue)) (e 0) ≤ w0')
    (longMove : ∀ z ∈ B30.run.good, ∀ s ∈ Ioc p U,
      B30.run.refCoordinate z (.inl (word, cue)) s ≤
        B30.run.refCoordinate z (.inl (word, cue)) (e q) + G30)
    (longCue : ∀ z ∈ B30.run.good, ∀ s ∈ Ioc p U, B30.run.refAct z cue s ≤ AF)
    (longWordFails : ∀ z ∈ B30.run.good, LinkedExclusion B30.run z word cue p U wF AF)
    (longState : ∀ z ∈ B30.run.good, LearningTargetWindow B30.run z state p U)
    (longRelease : ∀ z ∈ B30.run.good,
      p ≤ (B30.run.schedule z).release k30 ∧ (B30.run.schedule z).release k30 ≤ U)
    (shortStart : ∀ z ∈ B10.run.good, w0 ≤ B10.run.refCoordinate z (.inl (word, cue)) (e 0))
    (shortMove : ∀ z ∈ B10.run.good, ∀ s ∈ Ioc p' U',
      B10.run.refCoordinate z (.inl (word, cue)) (e 0) + G10 ≤
        B10.run.refCoordinate z (.inl (word, cue)) s)
    (shortCue : ∀ z ∈ B10.run.good, ∀ s ∈ Ioc p' U', aS ≤ B10.run.refAct z cue s)
    (shortWordRecalled : ∀ z ∈ B10.run.good, LinkedWindow B10.run z word cue p' U' wS aS)
    (shortRelease : ∀ z ∈ B10.run.good,
      p' ≤ (B10.run.schedule z).release k10 ∧ (B10.run.schedule z).release k10 ≤ U')
    (T4 : w0' - mm * ((1 - B30.run.data.toPhysicalBrownianData.data.β) * pm * sm -
        B30.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m +
          ∑ m ∈ Finset.range q, g m + G30 ≤ wF ∧ wS ≤ w0 + G10) :
    1 - B30.run.control.failure ≤ B30.run.data.μ.real {z | z ∈ B30.run.act k30 state p U ∧
      ∀ j, z ∉ B30.run.act j word p U} ∧
    B10.run.data.μ.real {z | (B10.run.record k10 z).2 = .inl state} ≤ B10.run.control.failure ∧
    1 - B30.run.control.failure - B10.run.control.failure ≤
      B30.run.data.μ.real {z | (B30.run.record k30 z).2 = .inl state} -
        B10.run.data.μ.real {z | (B10.run.record k10 z).2 = .inl state} ∧
    1 - B10.run.control.failure - B30.run.control.failure ≤ B30.run.data.μ.real {z |
      Real.exp (-A) * (mm * ((1 - B30.run.data.toPhysicalBrownianData.data.β) * pm * sm -
          B30.run.data.toPhysicalBrownianData.data.β * a0 * pp) * ∑ m ∈ Finset.range q, h m -
            ∑ m ∈ Finset.range q, g m) - B - Boff - B10.run.control.error -
              B30.run.control.error ≤
        B10.run.coordinate z (.inl (word, cue)) (e q + L) -
          B30.run.coordinate z (.inl (word, cue)) (e q + L)} :=
  result_04_22_clause_3_general B30.toNoise B10.toNoise word cue state hne k30 k10 q e h g hs
    T2gaps T2presence hpm hsm T2unreturned T2sign T2word hmm T2gain T2 T2loss paired common he0
    heq hL hT30 hT10 T3damping T3mismatch T3offset longStart longMove longCue longWordFails
    longState longRelease shortStart shortMove shortCue shortWordRecalled shortRelease T4

/-- 04.24 clause 1 (P1)–(P5a); ORDER O08. Admission-and-adapter: C, an admitted application with a
continuing-learning reference (every writer and III continue) and its corridor control. Own
conditions: the examined content i and its cue j, reference levels x*, W*, X=x_i-x*, U=W_ij-W*;
on the reference of every draw of the corridor event (P1)–(P2) on the rectangle [x*,x₊]×[W*,W₊]
at every time of [t0,t1] outside a measurable set M of intervening modes, all other coordinates
and the focus mode as they move on the reference (GrowthModes): i's complete I drift has
x-derivative at least -μ1 and W-derivative at least γ1, the link's complete II drift
x-derivative at least γ2 and W-derivative at least -μ2, the corner drifts at least -εx≤0 and
-εw≤0; during the intervening modes on M those bounds may fail and the complete drifts are only
at least -cx and -cw, whose costs κx=cx+γ1(W₊-W*) and κw=cw+γ2(x₊-x*) are added to the
allowance; the reference below x₊ and W₊ throughout; μ1,μ2≥0; (P5) the positive-mode start
(X,U)=s0(v,1), v=γ1/(μ1+λ+) at t0, positive μ1,μ2,γ1,γ2 with γ1γ2>μ1μ2; the comparison's lower
side positive: D_M,1(t)<s0e^{λ+(t-t0)}v and D_M,2(t)<s0e^{λ+(t-t0)} for t in [t0,t1],
D_M(t)=∫_{t0}^t e^{H(t-s)}(εx+1_M(s)κx, εw+1_M(s)κw)ds the allowance with the modes' costs; the
rival r's increases from t0 to t1 on the reference at most Bx (activity) and Bw (cue link);
(P5a) margins: s0(e^{λ+(t1-t0)}-1)v-D_M,1(t1)-Bx and s0(e^{λ+(t1-t0)}-1)-D_M,2(t1)-Bw both
exceed 4E. Supplied step: none; (P4) is derived from (P1)–(P2) by integrating along the
rectangle's sides, and the reference cannot leave the rectangle's lower sides before the end (a
first exit would contradict the comparison there), and the exact comparison
(X,U)(t)≥e^{Ht}(X,U)(t0)-D(t) for the cooperative H=[[-μ1,γ1],[γ2,-μ2]]. Conclusion: λ+>0, and
with probability at least 1-eps both actual leads over the rival, activity x_i-x_r and cue link
W_ij-W_rj, are larger at t1 than at t0. -/
@[clause "04.24" 1]
theorem result_04_24_clause_1 (C : AdmittedLearning Ω N n T Λ J) (i j r : Fin N)
    (M : Set ℝ)
    {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw Bx Bw : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.run.horizon) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hfeed : μ₁ * μ₂ < γ₁ * γ₂) (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P4pos : ∀ t ∈ Icc t0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)))
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (rivalBudget : ∀ z ∈ C.run.good, C.run.refAct z r t1 - C.run.refAct z r t0 ≤ Bx ∧
      C.run.refCoordinate z (.inl (r, j)) t1 - C.run.refCoordinate z (.inl (r, j)) t0 ≤ Bw)
    (P5a : 4 * C.run.control.error < s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew
            (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 - Bx ∧
      4 * C.run.control.error < s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) -
        modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 - Bw) :
    0 < growthRate μ₁ μ₂ γ₁ γ₂ ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inr (.inl i)) t0 - C.run.coordinate z (.inr (.inl r)) t0 <
        C.run.coordinate z (.inr (.inl i)) t1 - C.run.coordinate z (.inr (.inl r)) t1 ∧
      C.run.coordinate z (.inl (i, j)) t0 - C.run.coordinate z (.inl (r, j)) t0 <
        C.run.coordinate z (.inl (i, j)) t1 - C.run.coordinate z (.inl (r, j)) t1} :=
  result_04_24_clause_1_general C.toNoise i j r M h0 h01 h1 hμ₁ hμ₂ hγ₁ hγ₂ hfeed hM hex hew P1P2
    P4pos P5start rivalBudget P5a

/-- 04.24 clause 2 (P5b); ORDER O08. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: the examined content i
and its cue j, reference levels x*, W*, X=x_i-x*, U=W_ij-W*; on the reference of every draw of
the corridor event (P1)–(P2) on the rectangle [x*,x₊]×[W*,W₊] at every time of [t0,t1] outside a
measurable set M of intervening modes, all other coordinates and the focus mode as they move on
the reference (GrowthModes): i's complete I drift has x-derivative at least -μ1 and W-derivative
at least γ1, the link's complete II drift x-derivative at least γ2 and W-derivative at least
-μ2, the corner drifts at least -εx≤0 and -εw≤0; during the intervening modes on M those bounds
may fail and the complete drifts are only at least -cx and -cw, whose costs κx=cx+γ1(W₊-W*) and
κw=cw+γ2(x₊-x*) are added to the allowance; the reference below x₊ and W₊ throughout; μ1,μ2≥0;
(P5) the positive-mode start (X,U)=s0(v,1) at t0, γ1,γ2>0; the comparison's lower side positive:
D_M,1(t)<s0e^{λ+(t-t0)}v and D_M,2(t)<s0e^{λ+(t-t0)} for t in [t0,t1], D_M(t)=∫_{t0}^t
e^{H(t-s)}(εx+1_M(s)κx, εw+1_M(s)κw)ds the allowance with the modes' costs; the cue's activity
at t1 at least zm≥0 and its loss from t0 to t1 at most Bj; the four reference activities of i
and j at t0, t1 at most Xc; G_x=s0(e^{λ+(t1-t0)}-1)v-D_M,1(t1)≥0 and the (P5b) margin zm
G_x-x_i(t0)Bj>4E Xc+2E², x_i(t0)=x*+s0 v. Supplied step: none; (P4) is derived from (P1)–(P2) by
integrating along the rectangle's sides, and the reference cannot leave the rectangle's lower
sides before the end (a first exit would contradict the comparison there). Conclusion: with
probability at least 1-eps the actual cue link at t1 exceeds W*+s0e^{λ+(t1-t0)}-D_M,2(t1)-E and
the actual coactivity x_i x_j is strictly larger at t1 than at t0. -/
@[clause "04.24" 2]
theorem result_04_24_clause_2 (C : AdmittedLearning Ω N n T Λ J) (i j : Fin N)
    (M : Set ℝ)
    {t0 t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw zm Bj Xc : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.run.horizon) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M t0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P4pos : ∀ t ∈ Icc t0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t - t0)))
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i t0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) t0 - ws = s0)
    (cueFloor : ∀ z ∈ C.run.good, zm ≤ C.run.refAct z j t1)
    (cueLoss : ∀ z ∈ C.run.good, C.run.refAct z j t0 - C.run.refAct z j t1 ≤ Bj)
    (activityCap : ∀ z ∈ C.run.good, C.run.refAct z i t0 ≤ Xc ∧ C.run.refAct z i t1 ≤ Xc ∧
      C.run.refAct z j t0 ≤ Xc ∧ C.run.refAct z j t1 ≤ Xc)
    (hzm : 0 ≤ zm)
    (P5b : 4 * C.run.control.error * Xc + 2 * C.run.control.error ^ 2 <
      zm * (s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1) -
        (xs + s0 * growthDirection μ₁ μ₂ γ₁ γ₂) * Bj)
    (hGx : 0 ≤ s0 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) - 1) *
        growthDirection μ₁ μ₂ γ₁ γ₂ -
          modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t0)) -
          modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M t0 t1 -
          C.run.control.error ≤ C.run.coordinate z (.inl (i, j)) t1 - ws ∧
      C.run.coordinate z (.inr (.inl i)) t0 * C.run.coordinate z (.inr (.inl j)) t0 <
        C.run.coordinate z (.inr (.inl i)) t1 * C.run.coordinate z (.inr (.inl j)) t1} :=
  result_04_24_clause_2_general C.toNoise i j M h0 h01 h1 hμ₁ hμ₂ hγ₁ hγ₂ hM hex hew P1P2 P4pos
    P5start cueFloor cueLoss activityCap hzm P5b hGx

/-- 04.24 clause 4 (P5), (P7a); ORDER O08. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: the examined content i
and its cue j, reference levels x*, W*, X=x_i-x*, U=W_ij-W*; on the reference of every draw of
the corridor event (P1)–(P2) on the rectangle [x*,x₊]×[W*,W₊] at every time of [0,t1] outside a
measurable set M of intervening modes, all other coordinates and the focus mode as they move on
the reference (GrowthModes): i's complete I drift has x-derivative at least -μ1 and W-derivative
at least γ1, the link's complete II drift x-derivative at least γ2 and W-derivative at least
-μ2, the corner drifts at least -εx≤0 and -εw≤0; during the intervening modes on M those bounds
may fail and the complete drifts are only at least -cx and -cw, whose costs κx=cx+γ1(W₊-W*) and
κw=cw+γ2(x₊-x*) are added to the allowance; the reference below x₊ and W₊ throughout; μ1,μ2≥0;
(P5) the positive-mode start (X,U)=s0(v,1) at 0, s0>0, positive μ1,μ2,γ1,γ2 with γ1γ2>μ1μ2; the
comparison's lower side positive: D_M,1(t)<s0e^{λ+t}v and D_M,2(t)<s0e^{λ+t} for t in [0,t1],
D_M the allowance with the modes' costs; D*≥D_M,1,D_M,2 on [0,t1]. Supplied step: none; (P4) is
derived from (P1)–(P2) by integrating along the rectangle's sides, and the reference cannot
leave the rectangle's lower sides before the end (a first exit would contradict the comparison
there). Conclusion: with probability at least 1-eps, at every native return of i, a focus slot k
selecting i at time t≤t1, the actual displacements are at least s0e^{λ+t}v-D*-E and
s0e^{λ+t}-D*-E, kρ≤t (ρ the focus pause), and (P7a) λ+t is at most log((x₊-x*+D*)/(s0v)) and
log((W₊-W*+D*)/s0): the lower bound grows as e^{λ+t} at the returns and the return index is
bounded by the rectangle's ceilings. -/
@[clause "04.24" 4]
theorem result_04_24_clause_4 (C : AdmittedLearning Ω N n T Λ J) (i j : Fin N)
    (M : Set ℝ) {t1 xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew cx cw Dstar : ℝ} (h1 : t1 ≤ C.run.horizon)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hfeed : μ₁ * μ₂ < γ₁ * γ₂)
    (hs0 : 0 < s0) (hM : MeasurableSet M) (hex : 0 ≤ ex) (hew : 0 ≤ ew)
    (P1P2 : ∀ z ∈ C.run.good,
      GrowthModes C.run z i j M 0 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew cx cw)
    (P5start : ∀ z ∈ C.run.good, C.run.refAct z i 0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, j)) 0 - ws = s0)
    (P4pos : ∀ t ∈ Icc 0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t))
    (Dbound : ∀ t ∈ Icc 0 t1,
      modeAllowanceX μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t ≤ Dstar ∧
      modeAllowanceW μ₁ μ₂ γ₁ γ₂ ex ew (cx + γ₁ * (wm - ws)) (cw + γ₂ * (xm - xs)) M 0 t ≤ Dstar) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k t,
      ((C.run.focus z).search k).event = some (t, i) → t ≤ t1 →
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) * growthDirection μ₁ μ₂ γ₁ γ₂ - Dstar -
            C.run.control.error ≤ C.run.coordinate z (.inr (.inl i)) t - xs ∧
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * t) - Dstar - C.run.control.error ≤
          C.run.coordinate z (.inl (i, j)) t - ws ∧
        (k : ℝ) * C.run.data.pause true ≤ t ∧
        growthRate μ₁ μ₂ γ₁ γ₂ * t ≤
          Real.log ((xm - xs + Dstar) / (s0 * growthDirection μ₁ μ₂ γ₁ γ₂)) ∧
        growthRate μ₁ μ₂ γ₁ γ₂ * t ≤ Real.log ((wm - ws + Dstar) / s0)} :=
  result_04_24_clause_4_general C.toNoise i j M h1 hμ₁ hμ₂ hγ₁ hγ₂ hfeed hs0 hM hex hew P1P2
    P5start P4pos Dbound

/-- 04.33 clause 1 (TC1)–(TC6); ORDER O07. Admission-and-adapter: C, the continuing protocol's
admitted application with a continuing-learning reference and its corridor control. Own
conditions, on the reference of every draw of the corridor event, for the wrong answer w and its
cue j with reference levels x*, W*: (TC1) over the examination [0,t_ex] the growth rectangle for
w and its cue link (GrowthRectangle: on [x*,x₊]×[W*,W₊] the derivative bounds -μ1, γ1, γ2, -μ2
of the complete drifts, the corner drifts at least -εx, -εw, the reference below x₊, W₊),
positive μ1,μ2,γ1,γ2 with γ1γ2>μ1μ2; (TC2) the positive-mode start s0(v,1), s0>0, with the
comparison's lower side positive: D1(τ)<s0e^{λ+τ}v and D2(τ)<s0e^{λ+τ} for τ in [0,t_ex], D=∫0^τ
e^{Hu}(εx,εw)du; (TC4) the link's drift at least -F, F≥0, from t_ex to the deadline U, with
ℓ_W≥D2(t_ex)+F(U-t_ex); (TC5) t_ex>(1/λ+)log max{1,(W_need+ℓ_W-W*)/s0}; (TC3) at the read the
cue at least a on (p,U], t_ex≤p, and the wrong answer's certificate at link level W_need and cue
level a (LinkedWindow, any read); (TC6) the answer slot released in [p,U]. Supplied step: none;
the drift comparison is derived from (TC1)'s derivative and base bounds, and the growth bound
(TC2) from it. Conclusion: with probability at least 1-eps the first answer in [p,U] is the
wrong one; t_bad bounds the examination, not the response time. -/
@[clause "04.33" 1]
theorem result_04_33_clause_1 (C : AdmittedLearning Ω N n T Λ J) (k : ℕ)
    (wrong cue : Fin N) {tex p U xs ws xm wm s0 μ₁ μ₂ γ₁ γ₂ ex ew F ellW Wneed acue : ℝ}
    (htex : 0 ≤ tex) (htp : tex ≤ p) (hUH : U ≤ C.run.horizon)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hfeed : μ₁ * μ₂ < γ₁ * γ₂)
    (hs0 : 0 < s0)
    (TC1 : ∀ z ∈ C.run.good,
      GrowthRectangle C.run z wrong cue 0 tex xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew)
    (TC1pos : ∀ τ ∈ Icc 0 tex,
      (∫ u in (0:ℝ)..τ, (coopExp11 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      (∫ u in (0:ℝ)..τ, (coopExp21 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s0 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ))
    (TC2start : ∀ z ∈ C.run.good,
      C.run.refAct z wrong 0 - xs = s0 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (wrong, cue)) 0 - ws = s0)
    (hF : 0 ≤ F) (TC4retention : ∀ z ∈ C.run.good, ∀ s ∈ Icc tex U,
      -F ≤ C.run.refDrift z s (.inl (wrong, cue)))
    (TC4allowance : (∫ τ in (0:ℝ)..tex,
      (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew)) + F * (U - tex) ≤ ellW)
    (TC5 : 1 / growthRate μ₁ μ₂ γ₁ γ₂ * Real.log (max 1 ((Wneed + ellW - ws) / s0)) < tex)
    (readCue : ∀ z ∈ C.run.good, ∀ s ∈ Ioc p U, acue ≤ C.run.refAct z cue s)
    (TC3 : ∀ z ∈ C.run.good, LinkedWindow C.run z wrong cue p U Wneed acue)
    (TC6release : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act k wrong p U) :=
  result_04_33_clause_1_general C.toNoise k wrong cue htex htp hUH hμ₁ hμ₂ hγ₁ hγ₂ hfeed hs0 TC1
    TC1pos TC2start hF TC4retention TC4allowance TC5 readCue TC3 TC6release

/-- 04.32 clause 2 (C1)-(C3); ORDER O12 (repairs O07). Admission-and-adapter: C, the admitted
experiment as one continuous run with a continuing-learning reference (value learning, both writers
and every noise continue) and its corridor control; the positive rates η and nonnegative presences
are the admission's. Own conditions, along the actual run of every draw of the corridor event: the
high-reward colour c, the replacement colours, the familiar money contents M, one scalar value
element b at horizon τ with the identity surprise response k(δ)=δ; initially unvalued colours
(actual values zero at the start); over training [0,T_F]: (C1)-(C2) the colour's actual presence
times the money-forecast part of the actual surprise b(t)=Σ_{j∈M}(ṗ_j-p_j/τ)v_j integrates to at
least A_c, its presence times the negative part of the rest a=δ-b to at most B_c; every
replacement colour's to at most A_0 in magnitude and B_0 in absolute value; b_v at least each
colour's raw value allowance (the training noise bound); afterwards through the test end S≤H,
L_c≥η∫p_c|δ|+2b_{v,c} and L_0≥η∫p_n|δ|+2b_{v,n}, the post-training value noise charged at twice
its raw allowance; (C3) η(A_0+B_0)+b_v+L_0<η(A_c-B_c)-b_v-L_c. Supplied step: none; the value
integral (C1) on the actual run with its noise term, and the presences' and forecasts'
regularity, are derived. Conclusion: with probability at least 1-eps, at every time of [T_F,S]
the actual colour value is at least V_c^-=η(A_c-B_c)-b_v-L_c, every replacement colour's value is
at most V_0^+=η(A_0+B_0)+b_v+L_0 in magnitude, and the colour's exceeds it: training writes a
larger positive colour value that holds through the test. -/
@[clause "04.32" 2]
theorem result_04_32_clause_2 (C : AdmittedLearning Ω N n T Λ J) (c : Fin N)
    (neutral money : Finset (Fin N)) (b : Fin n) (a : T) {TF S Ac Bc A0 B0 Lc L0 bv : ℝ}
    (hTF : 0 ≤ TF) (hS : TF ≤ S) (hSH : S ≤ C.run.horizon)
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalBrownianData.data.response δ = δ)
    (unvalued : ∀ z ∈ C.run.good, C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) 0 = 0 ∧
      ∀ k ∈ neutral, C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) 0 = 0)
    (C1money : ∀ z ∈ C.run.good, Ac ≤ ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) c s *
        C.run.actForecast z money a b s)
    (C1rest : ∀ z ∈ C.run.good, ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) c s *
        max (-(C.run.actSurprise z a b s - C.run.actForecast z money a b s)) 0 ≤ Bc)
    (C2money : ∀ z ∈ C.run.good, ∀ k ∈ neutral, |∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) k s *
        C.run.actForecast z money a b s| ≤ A0)
    (C2rest : ∀ z ∈ C.run.good, ∀ k ∈ neutral, ∫ s in (0:ℝ)..TF,
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) k s *
        |C.run.actSurprise z a b s - C.run.actForecast z money a b s| ≤ B0)
    (trainingNoise : C.run.noiseAllowance (.inr (.inr (.inl (c, b, a)))) ≤ bv ∧
      ∀ k ∈ neutral, C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) ≤ bv)
    (laterChanges : ∀ z ∈ C.run.good,
      C.run.data.toPhysicalBrownianData.data.η b * (∫ s in TF..S,
        |actualPresence (C.run.data.toPhysicalBrownianData.globalData z) c s *
          C.run.actSurprise z a b s|) +
        2 * C.run.noiseAllowance (.inr (.inr (.inl (c, b, a)))) ≤ Lc ∧
      ∀ k ∈ neutral, C.run.data.toPhysicalBrownianData.data.η b * (∫ s in TF..S,
        |actualPresence (C.run.data.toPhysicalBrownianData.globalData z) k s *
          C.run.actSurprise z a b s|) +
        2 * C.run.noiseAllowance (.inr (.inr (.inl (k, b, a)))) ≤ L0)
    (C3 : C.run.data.toPhysicalBrownianData.data.η b * (A0 + B0) + bv + L0 <
      C.run.data.toPhysicalBrownianData.data.η b * (Ac - Bc) - bv - Lc) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc TF S,
      C.run.data.toPhysicalBrownianData.data.η b * (Ac - Bc) - bv - Lc ≤
        C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) t ∧
      ∀ k ∈ neutral, |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t| ≤
          C.run.data.toPhysicalBrownianData.data.η b * (A0 + B0) + bv + L0 ∧
        |C.run.coordinate z (.inr (.inr (.inl (k, b, a)))) t| <
          C.run.coordinate z (.inr (.inr (.inl (c, b, a)))) t} :=
  result_04_32_clause_2_general C.toNoise c neutral money b a hTF hS hSH identityResponse unvalued
    C1money C1rest C2money C2rest trainingNoise laterChanges C3

/-- 04.23 clause 4 (F5), (C8); ORDER O07. Admission-and-adapter: CH and CL, the imagery and
comparison applications (the same run may serve both, for an imagined item and its equally
presented control), each admitted with a continuing-learning reference and its own corridor
control; presences are nonnegative by admission. Own conditions, on each reference over each
corridor event: the rated items lH, lL, the calibrated rating R=ℓ·v at horizon a with weights ℓ,
any response k; the start ratings R_H(0)≥R0H and R_L(0)≤R0L; (F5) through the imagery interval
[t0,t1] the imagined item's presence at least pH and its projected write z=ℓ·(η⊙k(δ)) at least
zH≥0, the control's presence at most pL and write at most zL≥0; all other changes through the
read time Tr, ∫|pz| over [0,t0] and [t1,Tr], at most BH and BL; the specified scale ρ with
values in [0,B], the read bins: ρ≥qH≥0 from R0H+pH zH(t1-t0)-BH-(Σ|ℓ|)E_H up and ρ≤qL≤B up to
R0L+pL zL(t1-t0)+BL+(Σ|ℓ|)E_L; the scored ratings integrable. Supplied step: none; the value
write (III integrated) is derived. Conclusion: the expected scored rating of the imagined item
exceeds the control's by at least qH(1-eps_H)-qL-(B-qL)eps_L: a stronger imagery-related rating,
from the extra value write only. -/
@[clause "04.23" 4]
theorem result_04_23_clause_4 (CH CL : AdmittedLearning Ω N n T Λ J) (lH lL : Fin N)
    (ℓ : Fin n → ℝ) (a : T) (ρ : ℝ → ℝ) {t0 t1 Tr R0H R0L pH zH pL zL BH BL qH qL B : ℝ}
    (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ Tr) (hTH : Tr ≤ CH.run.horizon)
    (hTL : Tr ≤ CL.run.horizon)
    (startH : ∀ z ∈ CH.run.good, R0H ≤ CH.run.refRating z ℓ lH a 0)
    (startL : ∀ z ∈ CL.run.good, CL.run.refRating z ℓ lL a 0 ≤ R0L)
    (hzH : 0 ≤ zH) (hzL : 0 ≤ zL)
    (F5H : ∀ z ∈ CH.run.good, ∀ s ∈ Icc t0 t1,
      pH ≤ CH.run.refPresence z lH s ∧ zH ≤ CH.run.refRatingRate z ℓ a s)
    (F5L : ∀ z ∈ CL.run.good, ∀ s ∈ Icc t0 t1,
      CL.run.refPresence z lL s ≤ pL ∧ CL.run.refRatingRate z ℓ a s ≤ zL)
    (otherH : ∀ z ∈ CH.run.good,
      (∫ s in (0:ℝ)..t0, |CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s|) +
        (∫ s in t1..Tr, |CH.run.refPresence z lH s * CH.run.refRatingRate z ℓ a s|) ≤ BH)
    (otherL : ∀ z ∈ CL.run.good,
      (∫ s in (0:ℝ)..t0, |CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s|) +
        (∫ s in t1..Tr, |CL.run.refPresence z lL s * CL.run.refRatingRate z ℓ a s|) ≤ BL)
    (scale : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ B) (hqH : 0 ≤ qH) (hqL : qL ≤ B)
    (binH : ∀ x, R0H + pH * zH * (t1 - t0) - BH - (∑ b, |ℓ b|) * CH.run.control.error ≤ x →
      qH ≤ ρ x)
    (binL : ∀ x, x ≤ R0L + pL * zL * (t1 - t0) + BL + (∑ b, |ℓ b|) * CL.run.control.error →
      ρ x ≤ qL)
    (scoredH : Integrable (fun z ↦ ρ (∑ b, ℓ b * CH.run.coordinate z (.inr (.inr (.inl (lH, b, a))))
      Tr)) CH.run.data.μ)
    (scoredL : Integrable (fun z ↦ ρ (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a))))
      Tr)) CL.run.data.μ) :
    qH * (1 - CH.run.control.failure) - qL - (B - qL) * CL.run.control.failure ≤
      (∫ z, ρ (∑ b, ℓ b * CH.run.coordinate z (.inr (.inr (.inl (lH, b, a)))) Tr)
        ∂CH.run.data.μ) -
      ∫ z, ρ (∑ b, ℓ b * CL.run.coordinate z (.inr (.inr (.inl (lL, b, a)))) Tr)
        ∂CL.run.data.μ :=
  result_04_23_clause_4_general CH.toNoise CL.toNoise lH lL ℓ a ρ h0 h01 h1 hTH hTL startH startL
    hzH hzL F5H F5L otherH otherL scale hqH hqL binH binL scoredH scoredL

/-- 04.26 clause 2 (R2)-(R3); ORDER O12 (repairs O07). Admission-and-adapter: C, an admitted
application with a continuing-learning reference (every writer, III and the traces continue) and its
corridor control; presence's canonical derivative, nonnegative presences and positive η, τ are the
admission's. Own conditions, along the actual run of every draw of the corridor event through
[0,H], the one-thought class: content i, the one scalar value element b at horizon τ with the
identity surprise response, no primary delivery to b at the actual input, no other content's
value in i's actual surprise (oneThought), i's actual presence at most p+; a raw bound b_N on the
value innovation N=∫e^{-ηp²/2}dξ^v (p the actual presence, ξ^v the value coordinate's own noise;
its integration-by-parts value, pathwise since p has finite variation). Supplied step: none;
(R2)'s Z=e^{-ηp²/2}v, D4's chain rule ∫pṗ=(p²-p₀²)/2 and the stable kernel's remainder bound
2b_N are derived on the actual run. Conclusion: (i) with probability at least 1-eps less the mass
of the corridor event's draws on which N leaves [-b_N,b_N] somewhere in [0,H] (the Claim's (C7)
counts that excursion in its eps), at every t in [0,H] the actual value satisfies
|v(t)|≤A_v|v(0)|e^{-(η/τ)∫0^t p²}+B_v with A_v=e^{η(p+²-p(0)²)/2} and B_v=2e^{ηp+²/2}b_N, v(0),
p(0) and ∫p² the actual ones; (ii) on every draw of the corridor event |N(t)|≤b_v(1+η∫0^t p|ṗ|),
b_v the value coordinate's raw allowance, so the excursion's mass is zero for b_N at or above that
level. The loop's own presence discounts its value of either sign, with no outside input. -/
@[clause "04.26" 2]
theorem result_04_26_clause_2 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    (b : Fin n) (a : T) {pp bN : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalBrownianData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalBrownianData.data.reward
        ((C.run.data.toPhysicalBrownianData.globalData z).input s) b = 0)
    (oneThought : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.actForecast z (Finset.univ.erase i) a b s = 0)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i s ≤ pp) :
    1 - C.run.control.failure - C.run.data.μ.real {z | z ∈ C.run.good ∧
        z ∉ {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ), |C.run.valueNoise z i b a t| ≤ bN}} ≤
      C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) t| ≤
          Real.exp (C.run.data.toPhysicalBrownianData.data.η b *
              (pp ^ 2 - actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i 0 ^ 2) /
                2) *
            |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| *
            Real.exp (-(C.run.data.toPhysicalBrownianData.data.η b /
              C.run.data.toPhysicalBrownianData.data.τ a) * ∫ s in (0:ℝ)..t,
                actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i s ^ 2) +
          2 * Real.exp (C.run.data.toPhysicalBrownianData.data.η b * pp ^ 2 / 2) * bN} ∧
    ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.valueNoise z i b a t| ≤ C.run.noiseAllowance (.inr (.inr (.inl (i, b, a)))) *
        (1 + C.run.data.toPhysicalBrownianData.data.η b * ∫ s in (0:ℝ)..t,
          actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i s *
            |assembledPresenceRate C.run.data.toPhysicalBrownianData.data
              ((C.run.data.toPhysicalBrownianData.globalData z).state s) i|) :=
  result_04_26_clause_2_general C.toNoise i b a identityResponse noDelivery oneThought presenceCap

/-- 04.26 clauses 3 and 4 (R2)-(R6); ORDER O12 (repairs O07). Admission-and-adapter: C, an admitted
application with a continuing-learning reference and its corridor control; presence's canonical
derivative, nonnegative presences, positive η, τ and the attention read's regularity are the
admission's. Own conditions, along the actual run of every draw of the corridor event through
[0,H], the one-thought class: content i, the one scalar value element b at horizon τ with the
identity surprise response, no primary delivery to b, presence the single trace r_il with rate λ>0
(c(r)=r), no other content's value in i's surprise, the attention read Y=x+ζv with a fixed ζ,
activity at most x+, presence at most p+, start presence at least C0≥0 and start value at most V0
in magnitude, all actual; a raw bound b_N on the value innovation N, as in clause 2; (R6)
0<Q<C0²/(2λ); (R4) |ζ|e^{η(p+²-C0²)/2}V0e^{-(η/τ)Q}+x++|ζ|B_v≤ι-γ with γ>0 and
B_v=2e^{ηp+²/2}b_N. Supplied step: none; (R3) on the actual run, the exposure bound (R5) from D4
with nonnegative activity, and the stopping test on the actual attention score are derived.
Conclusion: with probability at least 1-eps less the mass of the corridor event's draws on which N
leaves [-b_N,b_N] somewhere in [0,H] (zero for b_N at or above clause 2's pathwise level), from
t_end=-(1/(2λ))log(1-2λQ/C0²) no focus search returns to i (clause 3), and its pulse is zero from
t_end+ρ through H (clause 4): the loop's own writes end its returns over the certified
interval. -/
@[clause "04.26" 3 4]
theorem result_04_26_clause_3 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    (b : Fin n) (a : T) (l : Λ) {ζ xp pp C0 V0 Q γ bN : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalBrownianData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalBrownianData.data.reward
        ((C.run.data.toPhysicalBrownianData.globalData z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalBrownianData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i s =
        mindTrace ((C.run.data.toPhysicalBrownianData.globalData z).state s) i l)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.attention z i s =
        C.run.coordinate z (.inr (.inl i)) s +
          ζ * C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.coordinate z (.inr (.inl i)) s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i s ≤ pp)
    (hC0 : 0 ≤ C0)
    (presenceStart : ∀ z ∈ C.run.good,
      C0 ≤ actualPresence (C.run.data.toPhysicalBrownianData.globalData z) i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| ≤ V0)
    (oneThought : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.actForecast z (Finset.univ.erase i) a b s = 0)
    (R6 : 0 < Q ∧ Q < C0 ^ 2 / (2 * C.run.data.toPhysicalBrownianData.data.rate l))
    (R4 : |ζ| * Real.exp (C.run.data.toPhysicalBrownianData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) * V0 *
        Real.exp (-(C.run.data.toPhysicalBrownianData.data.η b /
          C.run.data.toPhysicalBrownianData.data.τ a) * Q) + xp +
        |ζ| * (2 * Real.exp (C.run.data.toPhysicalBrownianData.data.η b * pp ^ 2 / 2) * bN) ≤
          C.run.data.reads.attentionBar - γ)
    (hγ : 0 < γ) :
    1 - C.run.control.failure - C.run.data.μ.real {z | z ∈ C.run.good ∧
        z ∉ {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ), |C.run.valueNoise z i b a t| ≤ bN}} ≤
      C.run.data.μ.real {z |
        (∀ k t, -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
            Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) ≤ t →
          ((C.run.focus z).search k).event ≠ some (t, i)) ∧
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
          -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
            Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) +
            C.run.data.pause true ≤ t →
          (C.run.data.toPhysicalBrownianData.globalData z).pulse t i = 0} :=
  result_04_26_clause_3_general C.toNoise i b a l identityResponse noDelivery hlr presenceTrace
    attentionRead activityCap presenceCap hC0 presenceStart valueStart oneThought R6 R4 hγ

/-- 04.33 clause 6 (TC8)-(TC10); ORDER O05. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control; presence's canonical derivative,
nonnegative presences, positive η, τ and the attention read's regularity are the admission's.
Own conditions, on the reference of every draw of the corridor event through [0,H]: content i,
the one scalar value element b at horizon τ with the identity surprise response, no primary
delivery to b, presence the single trace r_il with rate λ>0, the attention read Y=x+ζv, activity
at most x+, presence at most p+, start presence at least C0≥0 and start value at most V0; (TC9)
the other contents' forecast Σ_(j≠i)(ṗ_j-p_j/τ)v_j at most Ω+ in magnitude; 0<Q<C0²/(2λ); (TC10)
|ζ|e^{η(p+²-C0²)/2}V0e^{-(η/τ)Q}+x++|ζ|e^{ηp+²/2}ηp+Ω+H≤ι-γ, γ above the attention score error.
Supplied step: none; the other-content charge ε_other=e^{ηp+²/2}ηp+Ω+H enters (TC9) from III's
exact solution. Conclusion: with probability at least 1-eps, from t_end=-(1/(2λ))log(1-2λQ/C0²)
no focus search returns to i and its pulse is zero from t_end+ρ through H, other contents'
attention left free. -/
@[clause "04.33" 6]
theorem result_04_33_clause_6 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    (b : Fin n) (a : T) (l : Λ) {ζ xp pp C0 V0 Om Q γ : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalBrownianData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalBrownianData.data.reward ((C.run.reference z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalBrownianData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s = C.run.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refAttention z i s = C.run.refAct z i s + ζ * C.run.refValue z i b a s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ), C.run.refAct z i s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s ≤ pp)
    (hC0 : 0 ≤ C0) (presenceStart : ∀ z ∈ C.run.good, C0 ≤ C.run.refPresence z i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.refValue z i b a 0| ≤ V0)
    (TC9other : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.run.data.toPhysicalBrownianData.data.rate l))
    (TC10 : |ζ| * Real.exp (C.run.data.toPhysicalBrownianData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.run.data.toPhysicalBrownianData.data.η b /
          C.run.data.toPhysicalBrownianData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.run.data.toPhysicalBrownianData.data.η b * pp ^ 2 / 2) *
          (C.run.data.toPhysicalBrownianData.data.η b * pp * Om * C.run.horizon)) ≤
        C.run.data.reads.attentionBar - γ)
    (attentionMargin : C.run.control.scoreError _ C.experiment.admission.attention_lipschitz < γ) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k t, -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) ≤ t →
        ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) +
          C.run.data.pause true ≤ t →
        (C.run.data.toPhysicalBrownianData.globalData z).pulse t i = 0} :=
  result_04_33_clause_6_general C.toNoise i b a l identityResponse noDelivery hlr presenceTrace
    attentionRead activityCap presenceCap hC0 presenceStart valueStart TC9other hQ hQC TC10
    attentionMargin

/-- 04.33 clause 4 (TC1)–(TC2), (TC8)–(TC10), paragraph 4's common certificate; ORDER O07.
Admission-and-adapter: C, an admitted application with a continuing-learning reference and its
corridor control; presence's canonical derivative, nonnegative presences, positive η, τ and the
attention read's regularity are the admission's. Own conditions, on the reference of every draw
of the corridor event: the ending certificate for content i of 04.33 clause 6 (scalar value b at
horizon τ, identity response, no delivery, single trace with rate λ, Y=x+ζv, caps x+ and p+,
start bounds C0, V0, other-content forecast at most Ω+, 0<Q<C0²/(2λ) and (TC10) with γ above the
attention score error); the growth interval [t2,t1]⊆[0,H] begins after the ending, t_end≤t2;
over it the growth certificate for i and its cue: (TC1) the growth rectangle (GrowthRectangle:
derivative bounds -μ1, γ1, γ2, -μ2, corner drifts at least -εx, -εw, the reference below x₊,
W₊), γ1,γ2>0, (TC2) the positive-mode displacement s1(v,1) at t2 with the comparison's lower
side positive: D1(τ)<s1e^{λ+τ}v and D2(τ)<s1e^{λ+τ} for τ in [0,t1-t2], D=∫0^τ e^{Hu}(εx,εw)du,
and the margins s1(e^{λ+(t1-t2)}-1)v-D1>2E and s1(e^{λ+(t1-t2)}-1)-D2>2E. Supplied step: none;
the drift comparison is derived from (TC1)'s derivative and base bounds. Conclusion: with
probability at least 1-eps, on one event, no focus search returns to i from t_end on, in
particular none in [t2,t1], while the actual activity of i and its cue link both increase from
t2 to t1: value ends attention's returns while activity and link still grow. -/
@[clause "04.33" 4]
theorem result_04_33_clause_4 (C : AdmittedLearning Ω N n T Λ J) (i cue : Fin N)
    (b : Fin n) (a : T) (l : Λ)
    {ζ xp pp C0 V0 Om Q γ t2 t1 xs ws xm wm s1 μ₁ μ₂ γ₁ γ₂ ex ew : ℝ}
    (identityResponse : ∀ δ : Fin n → ℝ, C.run.data.toPhysicalBrownianData.data.response δ = δ)
    (noDelivery : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.data.toPhysicalBrownianData.data.reward ((C.run.reference z).input s) b = 0)
    (hlr : 0 < C.run.data.toPhysicalBrownianData.data.rate l)
    (presenceTrace : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s = C.run.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refAttention z i s = C.run.refAct z i s + ζ * C.run.refValue z i b a s)
    (activityCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ), C.run.refAct z i s ≤ xp)
    (presenceCap : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refPresence z i s ≤ pp)
    (hC0 : 0 ≤ C0) (presenceStart : ∀ z ∈ C.run.good, C0 ≤ C.run.refPresence z i 0)
    (valueStart : ∀ z ∈ C.run.good, |C.run.refValue z i b a 0| ≤ V0)
    (TC9other : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      |C.run.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.run.data.toPhysicalBrownianData.data.rate l))
    (TC10 : |ζ| * Real.exp (C.run.data.toPhysicalBrownianData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.run.data.toPhysicalBrownianData.data.η b /
          C.run.data.toPhysicalBrownianData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.run.data.toPhysicalBrownianData.data.η b * pp ^ 2 / 2) *
          (C.run.data.toPhysicalBrownianData.data.η b * pp * Om * C.run.horizon)) ≤
        C.run.data.reads.attentionBar - γ)
    (attentionMargin : C.run.control.scoreError _ C.experiment.admission.attention_lipschitz < γ)
    (h2 : 0 ≤ t2) (h21 : t2 ≤ t1) (h1 : t1 ≤ C.run.horizon) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (afterEnding : -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
      Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) ≤ t2)
    (TC1 : ∀ z ∈ C.run.good, GrowthRectangle C.run z i cue t2 t1 xs ws xm wm μ₁ μ₂ γ₁ γ₂ ex ew)
    (TC1pos : ∀ τ ∈ Icc 0 (t1 - t2),
      (∫ u in (0:ℝ)..τ, (coopExp11 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s1 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ) * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      (∫ u in (0:ℝ)..τ, (coopExp21 μ₁ μ₂ γ₁ γ₂ u * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ u * ew)) <
        s1 * Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * τ))
    (TC2start : ∀ z ∈ C.run.good, C.run.refAct z i t2 - xs = s1 * growthDirection μ₁ μ₂ γ₁ γ₂ ∧
      C.run.refCoordinate z (.inl (i, cue)) t2 - ws = s1)
    (growthMargin : 2 * C.run.control.error <
        s1 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) - 1) * growthDirection μ₁ μ₂ γ₁ γ₂ -
          (∫ τ in (0:ℝ)..(t1 - t2),
            (coopExp11 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp12 μ₁ μ₂ γ₁ γ₂ τ * ew)) ∧
      2 * C.run.control.error < s1 * (Real.exp (growthRate μ₁ μ₂ γ₁ γ₂ * (t1 - t2)) - 1) -
          (∫ τ in (0:ℝ)..(t1 - t2),
            (coopExp21 μ₁ μ₂ γ₁ γ₂ τ * ex + coopExp22 μ₁ μ₂ γ₁ γ₂ τ * ew))) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k t, -(1 / (2 * C.run.data.toPhysicalBrownianData.data.rate l)) *
          Real.log (1 - 2 * C.run.data.toPhysicalBrownianData.data.rate l * Q / C0 ^ 2) ≤ t →
        ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      (∀ k t, t ∈ Icc t2 t1 → ((C.run.focus z).search k).event ≠ some (t, i)) ∧
      C.run.coordinate z (.inr (.inl i)) t2 < C.run.coordinate z (.inr (.inl i)) t1 ∧
      C.run.coordinate z (.inl (i, cue)) t2 < C.run.coordinate z (.inl (i, cue)) t1} :=
  result_04_33_clause_4_general C.toNoise i cue b a l identityResponse noDelivery hlr
    presenceTrace attentionRead activityCap presenceCap hC0 presenceStart valueStart TC9other hQ
    hQC TC10 attentionMargin h2 h21 h1 hγ₁ hγ₂ afterEnding TC1 TC1pos TC2start growthMargin

/-- 04.23 clause 3 (F2)–(F4), the joint false "day one, did" sequence; ORDER O07.
Admission-and-adapter: Dn and Dk, the n-repetition and k-repetition imagery applications, each
admitted with a continuing-learning reference and its own corridor control; loss rates are
nonnegative by admission. Own conditions, on each reference over each corridor event, for the
event–feature relation (i,j): (F2) dose n, cn≥0 episodes [en(m+1)-h, en(m+1)] in [0,H] of
duration h≥0 with loss rate at most a and forcing at least f≥0 in each, start W(en 0)≥w0≥0, each
preceded by a fall of at most g_m≥0 from the checkpoint en m; dose k, ck≥0 episodes with loss
rate at least a' and forcing at most f'≥0, start at most w0', each preceded by a rise of at most
g'_m; zero episodes (no imagining) allowed for either dose; (F3) through the test window [p0,U1]
the relation at least its value at en cn less B_ret, and at most its value at ek ck plus B'_ret;
the margins wlo ≤ L_n - Σg - B_ret and U_k + Σg' + B'_ret ≤ whi; the criterion law, F_Θ at the
dose-n lower corner equal to Flo and at the dose-k upper corner equal to Fhi; (F4) on the dose-n
criterion region with the relation at least wlo, the OLD and DID target windows and their
releases at k0 and k1; off the dose-k region with the relation at most whi, an exclusion of OLD
or of DID. Supplied step: none; the episode envelopes (E) with gaps carried, not reset, are
derived. Conclusion: Flo - eps_n ≤ P_n(OLD then DID), P_k(OLD then DID) ≤ Fhi + eps_k, and their
difference is at least Flo - Fhi - eps_n - eps_k. -/
@[clause "04.23" 3]
theorem result_04_23_clause_3 (Dn Dk : AdmittedLearning Ω N n T Λ J) (i j old did : Fin N)
    (k0 k1 cn ck : ℕ) (en ek gn gk : ℕ → ℝ) (ΘOn ΘDn ΘOk ΘDk : Ω → ℝ)
    {h p0 U0 p1 U1 ap fm am fp w0 w0' Bret Bret' wlo whi zOlo zDlo zOhi zDhi Flo Fhi : ℝ}
    (hh : 0 ≤ h)
    (hsn : ∀ m < cn, 0 ≤ en (m + 1) - h ∧ en (m + 1) ≤ Dn.run.horizon)
    (hsk : ∀ m < ck, 0 ≤ ek (m + 1) - h ∧ ek (m + 1) ≤ Dk.run.horizon)
    (hap : 0 < ap) (hfm : 0 ≤ fm) (ham : 0 < am) (hfp : 0 ≤ fp) (hw0 : 0 ≤ w0)
    (hgn : ∀ m, 0 ≤ gn m) (hgk : ∀ m, 0 ≤ gk m)
    (F2start : ∀ z ∈ Dn.run.good, w0 ≤ Dn.run.refCoordinate z (.inl (i, j)) (en 0))
    (F2n : ∀ z ∈ Dn.run.good, ∀ m < cn, ∀ s ∈ Icc (en (m + 1) - h) (en (m + 1)),
      Dn.run.refLoss z i j s ≤ ap ∧ fm ≤ Dn.run.refForcing z i j s)
    (F2gapn : ∀ z ∈ Dn.run.good, ∀ m < cn,
      Dn.run.refCoordinate z (.inl (i, j)) (en m) - gn m ≤
        Dn.run.refCoordinate z (.inl (i, j)) (en (m + 1) - h))
    (F3n : ∀ z ∈ Dn.run.good, ∀ s ∈ Icc p0 U1,
      Dn.run.refCoordinate z (.inl (i, j)) (en cn) - Bret ≤
        Dn.run.refCoordinate z (.inl (i, j)) s)
    (F2start' : ∀ z ∈ Dk.run.good, Dk.run.refCoordinate z (.inl (i, j)) (ek 0) ≤ w0')
    (F2k : ∀ z ∈ Dk.run.good, ∀ m < ck, ∀ s ∈ Icc (ek (m + 1) - h) (ek (m + 1)),
      am ≤ Dk.run.refLoss z i j s ∧ Dk.run.refForcing z i j s ≤ fp)
    (F2gapk : ∀ z ∈ Dk.run.good, ∀ m < ck,
      Dk.run.refCoordinate z (.inl (i, j)) (ek (m + 1) - h) ≤
        Dk.run.refCoordinate z (.inl (i, j)) (ek m) + gk m)
    (F3k : ∀ z ∈ Dk.run.good, ∀ s ∈ Icc p0 U1,
      Dk.run.refCoordinate z (.inl (i, j)) s ≤
        Dk.run.refCoordinate z (.inl (i, j)) (ek ck) + Bret')
    (F3margins : wlo ≤ w0 * Real.exp (-ap * (cn * h)) + fm / ap * (1 - Real.exp (-ap * (cn * h))) -
        ∑ m ∈ Finset.range cn, gn m - Bret ∧
      max w0' 0 * Real.exp (-am * (ck * h)) + fp / am * (1 - Real.exp (-am * (ck * h))) +
        ∑ m ∈ Finset.range ck, gk m + Bret' ≤ whi)
    (criterionLaw : Dn.run.data.μ.real {z | ΘOn z ≤ zOlo ∧ ΘDn z ≤ zDlo} = Flo ∧
      Dk.run.data.μ.real {z | ΘOk z ≤ zOhi ∧ ΘDk z ≤ zDhi} = Fhi)
    (F4lower : ∀ z ∈ Dn.run.good, ΘOn z ≤ zOlo → ΘDn z ≤ zDlo →
      (∀ s ∈ Icc p0 U1, wlo ≤ Dn.run.refCoordinate z (.inl (i, j)) s) →
      LearningTargetWindow Dn.run z old p0 U0 × LearningTargetWindow Dn.run z did p1 U1)
    (F4lowerRelease : ∀ z ∈ Dn.run.good,
      (p0 ≤ (Dn.run.schedule z).release k0 ∧ (Dn.run.schedule z).release k0 ≤ U0) ∧
      (p1 ≤ (Dn.run.schedule z).release k1 ∧ (Dn.run.schedule z).release k1 ≤ U1))
    (F4upper : ∀ z ∈ Dk.run.good, ¬(ΘOk z ≤ zOhi ∧ ΘDk z ≤ zDhi) →
      (∀ s ∈ Icc p0 U1, Dk.run.refCoordinate z (.inl (i, j)) s ≤ whi) →
      LearningExclusion Dk.run z old p0 U0 ⊕ LearningExclusion Dk.run z did p1 U1) :
    Flo - Dn.run.control.failure ≤ Dn.run.data.μ.real
      {z | z ∈ Dn.run.act k0 old p0 U0 ∧ z ∈ Dn.run.act k1 did p1 U1} ∧
    Dk.run.data.μ.real {z | z ∈ Dk.run.act k0 old p0 U0 ∧ z ∈ Dk.run.act k1 did p1 U1} ≤
      Fhi + Dk.run.control.failure ∧
    Flo - Fhi - Dn.run.control.failure - Dk.run.control.failure ≤
      Dn.run.data.μ.real {z | z ∈ Dn.run.act k0 old p0 U0 ∧ z ∈ Dn.run.act k1 did p1 U1} -
        Dk.run.data.μ.real {z | z ∈ Dk.run.act k0 old p0 U0 ∧ z ∈ Dk.run.act k1 did p1 U1} :=
  result_04_23_clause_3_general Dn.toNoise Dk.toNoise i j old did k0 k1 cn ck en ek gn gk ΘOn ΘDn
    ΘOk ΘDk hh hsn hsk hap hfm ham hfp hw0 hgn hgk F2start F2n F2gapn F3n F2start' F2k F2gapk F3k
    F3margins criterionLaw F4lower F4lowerRelease F4upper

/-- 04.21 clause 1 (S2)–(S4), the later mean-count rebound; ORDER O08. Admission-and-adapter: S and
E, the suppression-first and expression-first applications, each admitted with a
continuing-learning reference and its own corridor control. Own conditions, on each reference
over each corridor event, for the thought w (the bear) and the report output b (speech or bell,
an output of S). In S's expression window [Ls,Us]⊆[0,H], Ls≥0: every other output below the
action bar minus the score error on [Ls,Us], and every output below it on [Ls+rs-θ,Ls) (the
pending pause, 0≤rs≤ts); the lower cycles (S2)–(S3): from Ls (if Ls+ts≤Us) and after each actual
report at τ with τ+ds≤Us, a reset of length ℓ, 0≤ℓ≤ the cycle time, after which b's activity is
at least x₋, its target at least L_s (the (C6)/(C3) target of (S1)'s retained link, any source)
until the return, the held curve reaching the activity need, and from need b's read at the bar
plus the error, the first return within ts and each later within ds≥θ (release eligibility
included); the renewals of (S2): after every report of b, before the window or in it with
τ+ds≤Us, the thought's activity falls below the awareness bar by more than the state error and
later rises above it by more than the error, b's read below its bar until that re-entry
(ReportRenewal); the first report in the window needs no renewal inside it, a thought never
reported or renewed before Ls counts. In E's initial expression window [Le,Ue]⊆[0,H], Le≤Ue, the
upper cycles: for te≥0 from Le b's read below the bar minus the error while its activity is
under the held curve from x₊ toward U_e, and after each actual report no qualifying report
during its reset and the same held read after it, for de from the report. Supplied step: none;
the renewed-report counts, their bounds n_s=[1+⌊(Us-Ls-ts)/ds⌋]_+ and
n_e=[1+⌊(Ue-Le-te)/max{θ,de}⌋]_+ and the slot bound B=[1+⌊(Ue-Le)/θ⌋]_+ are derived. Conclusion:
E N_s - E N_e ≥ (n_s-n_e) - n_s ε_S - (B-n_e) ε_E, N each window's count of renewed reports of
the thought (an act of b after an exit and re-entry of w since b's previous act, not every
emission) and ε each corridor failure; at a common ε this is (S4), (n_s-n_e)(1-ε)-Bε. -/
@[clause "04.21" 1]
theorem result_04_21_clause_1 (S E : AdmittedLearning Ω N n T Λ J) (b w : Fin N)
    {Ls Us rs ts ds Le Ue te de : ℝ} (hLs : 0 ≤ Ls) (hUs : Us ≤ S.run.horizon)
    (hrs : 0 ≤ rs) (hrsts : rs ≤ ts) (hds : S.run.data.pause false ≤ ds)
    (hUe : Ue ≤ E.run.horizon) (hLeUe : Le ≤ Ue) (hte : 0 ≤ te)
    (output : S.run.data.reads.outputs b = true)
    (pendingS : ∀ z ∈ S.run.good, ∀ t ∈ Ico (Ls + rs - S.run.data.pause false) Ls, 0 ≤ t →
      ∀ j, S.run.data.reads.outputs j = true →
        S.run.score z j t < S.run.data.reads.actionBar - S.run.error)
    (firstS : ∀ z ∈ S.run.good, Ls + ts ≤ Us → ReportReturnLower S.run z b Ls ts)
    (priorRenewalS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ < Ls →
      ReportRenewal S.run z b w τ)
    (cycleS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ ∈ Icc Ls Us →
      τ + ds ≤ Us → ReportReturnLower S.run z b τ ds)
    (cycleRenewalS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) →
      τ ∈ Icc Ls Us → τ + ds ≤ Us → ReportRenewal S.run z b w τ)
    (rivalsS : ∀ z ∈ S.run.good, ∀ j, j ≠ b → S.run.data.reads.outputs j = true →
      ∀ t ∈ Icc Ls Us, S.run.score z j t < S.run.data.reads.actionBar - S.run.error)
    (firstE : ∀ z ∈ E.run.good, ReportHeld E.run z b Le te)
    (cycleE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ ∈ Icc Le Ue →
      ReportReturnUpper E.run z b τ de) :
    let ns : ℝ := (1 + ⌊(Us - Ls - ts) / ds⌋).toNat
    let ne : ℝ := (1 + ⌊(Ue - Le - te) / max (E.run.data.pause false) de⌋).toNat
    let B : ℝ := (1 + ⌊(Ue - Le) / E.run.data.pause false⌋).toNat
    ns - ne - ns * S.run.control.failure - (B - ne) * E.run.control.failure ≤
      (∫ z, S.run.renewedCount b w Ls Us z ∂S.run.data.μ) -
        ∫ z, E.run.renewedCount b w Le Ue z ∂E.run.data.μ :=
  result_04_21_clause_1_general S.toNoise E.toNoise b w hLs hUs hrs hrsts hds hUe hLeUe hte output
    pendingS firstS priorRenewalS cycleS cycleRenewalS rivalsS firstE cycleE

/-- 04.21 clause 2 (S2)–(S3), (C8), fewer reports during suppression; ORDER O08.
Admission-and-adapter: S and E, the suppression-first and expression-first applications, each
admitted with a continuing-learning reference and its own corridor control. Own conditions, on
each reference over each corridor event, for the thought w and the report output b (an output of
E). In E's initial expression window [Le,Ue]⊆[0,H], Le≥0: every other output below the action
bar minus the score error on [Le,Ue], and every output below it on [Le+re-θ,Le) (0≤re≤te); the
lower cycles (S2)–(S3) from Le (if Le+te≤Ue) and after each actual report at τ with τ+de≤Ue, as
in clause 1 (reset, target at least L_e, held curve reaching the need, read at the bar plus the
error; first return within te, each later within de≥θ); the renewals of (S2) after every report
of b, before the window or in it with τ+de≤Ue, b held below its bar until the re-entry
(ReportRenewal); the first report in the window needs no renewal inside it. In S's suppression
window [Lq,Uq]⊆[0,H], Lq≤Uq, the upper cycles: for tq≥0 from Lq b's read below the bar minus the
error under the held curve from x₊ toward U_q, and after each actual report no qualifying report
during its reset and the same held read after it, for dq. Supplied step: none; the
renewed-report counts and their bounds n_e=[1+⌊(Ue-Le-te)/de⌋]_+,
n_q=[1+⌊(Uq-Lq-tq)/max{θ,dq}⌋]_+ and B=[1+⌊(Uq-Lq)/θ⌋]_+ are derived. Conclusion: E N_e - E N_q
≥ (n_e-n_q) - n_e ε_E - (B-n_q) ε_S, N the counts of renewed reports of the thought: the target
can be reported less during suppression itself, by a strict count separation of the two windows,
not by a smaller target alone. -/
@[clause "04.21" 2]
theorem result_04_21_clause_2 (S E : AdmittedLearning Ω N n T Λ J) (b w : Fin N)
    {Le Ue re te de Lq Uq tq dq : ℝ} (hLe : 0 ≤ Le) (hUe : Ue ≤ E.run.horizon)
    (hre : 0 ≤ re) (hrete : re ≤ te) (hde : E.run.data.pause false ≤ de)
    (hUq : Uq ≤ S.run.horizon) (hLqUq : Lq ≤ Uq) (htq : 0 ≤ tq)
    (output : E.run.data.reads.outputs b = true)
    (pendingE : ∀ z ∈ E.run.good, ∀ t ∈ Ico (Le + re - E.run.data.pause false) Le, 0 ≤ t →
      ∀ j, E.run.data.reads.outputs j = true →
        E.run.score z j t < E.run.data.reads.actionBar - E.run.error)
    (firstE : ∀ z ∈ E.run.good, Le + te ≤ Ue → ReportReturnLower E.run z b Le te)
    (priorRenewalE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ < Le →
      ReportRenewal E.run z b w τ)
    (cycleE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) → τ ∈ Icc Le Ue →
      τ + de ≤ Ue → ReportReturnLower E.run z b τ de)
    (cycleRenewalE : ∀ z ∈ E.run.good, ∀ k τ, E.run.record k z = (τ, .inl b) →
      τ ∈ Icc Le Ue → τ + de ≤ Ue → ReportRenewal E.run z b w τ)
    (rivalsE : ∀ z ∈ E.run.good, ∀ j, j ≠ b → E.run.data.reads.outputs j = true →
      ∀ t ∈ Icc Le Ue, E.run.score z j t < E.run.data.reads.actionBar - E.run.error)
    (firstS : ∀ z ∈ S.run.good, ReportHeld S.run z b Lq tq)
    (cycleS : ∀ z ∈ S.run.good, ∀ k τ, S.run.record k z = (τ, .inl b) → τ ∈ Icc Lq Uq →
      ReportReturnUpper S.run z b τ dq) :
    let ne : ℝ := (1 + ⌊(Ue - Le - te) / de⌋).toNat
    let nq : ℝ := (1 + ⌊(Uq - Lq - tq) / max (S.run.data.pause false) dq⌋).toNat
    let B : ℝ := (1 + ⌊(Uq - Lq) / S.run.data.pause false⌋).toNat
    ne - nq - ne * E.run.control.failure - (B - nq) * S.run.control.failure ≤
      (∫ z, E.run.renewedCount b w Le Ue z ∂E.run.data.μ) -
        ∫ z, S.run.renewedCount b w Lq Uq z ∂S.run.data.μ :=
  result_04_21_clause_2_general S.toNoise E.toNoise b w hLe hUe hre hrete hde hUq hLqUq htq output
    pendingE firstE priorRenewalE cycleE cycleRenewalE rivalsE firstS cycleS

end
end MindFormal

namespace MindFormal
noncomputable section
set_option linter.style.longLine false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- 04.26; ORDER L38; clauses 2, 3, 4. P: Ω, N, n, T, Λ, J, their displayed measurable/finiteness instances and E (the existing admitted experiment, ground and native construction). E: the displayed Subsingleton (Fin N) instance is the entry one-content class. E: H, B, hH, i, l, b, a, hpres, hderiv, hresponse, hη, hτ, hlam, hzero, hreward, ζ, γ, bN, hγ, hbN, p0, v0, hstart, hread, hmargin, hQ, hfinish, hfailure. The actual D4-weighted innovation is identified with its Ito integral and charged on a common event of mass at least 1 minus epsilon. Either initial value sign satisfies R3 with the actual exposure, all native focus returns are excluded from the explicit R6 clock, and every last pulse expires by that clock plus the native pause. This is the entry ending class, through the declared finite horizon. No supplied step. Full parameter readings and scope: Chapters/L38.md. -/
@[clause "04.26" 2 3 4]
theorem result_04_26_own
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J] [Subsingleton (Fin N)]
    (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (B : OwnBox E H) (hH : H ≤ E.horizon)
    (i : Fin N) (l : Λ) (b : Fin n) (a : T)
    (hpres : ∀ r, 0 ≤ r → E.mind.drift.presence r=r l)
    (hderiv : ∀ r, 0 ≤ r → ∀ k, E.mind.drift.presenceDerivative r k=if k=l then 1 else 0)
    (hresponse : ∀ δ, E.mind.drift.response δ=δ)
    (hη : 0 < E.mind.drift.η b) (hτ : 0 < E.mind.drift.τ a)
    (hlam : 0 < E.mind.drift.rate l)
    (hzero : ∀ u ∈ B.inputs, u=0) (hreward : E.mind.drift.reward 0 b=0)
    (ζ γ bN : ℝ) (hγ : 0 < γ) (hbN : 0 < bN)
    (p0 v0 : Ω → ℝ)
    (hstart : ∀ ω ∈ B.stream,
      mindTrace (E.start.state ω).val i l=p0 ω ∧
      mindValue (E.start.state ω).val i b a=v0 ω ∧
      0 < p0 ω ∧ 0 < ζ*v0 ω ∧
      E.mind.reads.awarenessBar ≤ mindActivity (E.start.state ω).val i ∧
      E.mind.reads.attentionBar < mindActivity (E.start.state ω).val i+ζ*v0 ω)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      E.mind.reads.attention (physicalReadState i s)=mindActivity s.val i+ζ*mindValue s.val i b a)
    (hmargin : B.X < E.mind.reads.attentionBar-γ-
      |ζ| *(2*Real.exp (E.mind.drift.η b*B.Xr^2/2)*bN))
    (hQ : ∀ ω ∈ B.stream,
      0 < valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
        B.X E.mind.reads.attentionBar γ bN ∧
      valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
        B.X E.mind.reads.attentionBar γ bN < (p0 ω)^2/(2*E.mind.drift.rate l))
    (hfinish : ∀ ω ∈ B.stream,
      exposureClock (E.mind.drift.rate l) (p0 ω)
        (valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
          B.X E.mind.reads.attentionBar γ bN)+E.mind.pause true < H)
    (hfailure : min 1 (B.errorProbability+ItoFiltration.projectedNoisePrice bN
      (B.loading (.inr (.inr (.inl (i,b,a))))) H) < 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-min 1 (B.errorProbability+ItoFiltration.projectedNoisePrice bN
        (B.loading (.inr (.inr (.inl (i,b,a))))) H) ≤ E.ground.μ.real good ∧
      0 < E.ground.μ.real good ∧ ∀ ω ∈ good,
        let G := E.supportHistory ω
        let Q := valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr
          (p0 ω) (v0 ω) B.X E.mind.reads.attentionBar γ bN
        let finish := exposureClock (E.mind.drift.rate l) (p0 ω) Q
        finish+E.mind.pause true < H ∧ (∀ t ∈ Icc (0 : ℝ) H,
          |mindValue (G.state t) i b a| ≤
            Real.exp (E.mind.drift.η b*(B.Xr^2-(p0 ω)^2)/2)*|v0 ω| *
              Real.exp (-(E.mind.drift.η b/E.mind.drift.τ a)*
                ∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2)+
            2*Real.exp (E.mind.drift.η b*B.Xr^2/2)*bN) ∧
        (∀ t ∈ Icc finish H,
          G.reads.attention (physicalReadState i (G.realPath t)) ≤ E.mind.reads.attentionBar-γ) ∧
        (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
        (∀ t ∈ Icc (0 : ℝ) H, finish+E.mind.pause true ≤ t → ∀ j, G.pulse t j=0) := by
  exact StateExperiment.own_thought_termination
    (E := E) (H := H) (B := B) (hH := hH)
    (i := i) (l := l) (b := b) (a := a)
    (hpres := hpres) (hderiv := hderiv) (hresponse := hresponse) (hη := hη)
    (hτ := hτ) (hlam := hlam) (hzero := hzero) (hreward := hreward)
    (ζ := ζ) (γ := γ) (bN := bN) (hγ := hγ)
    (hbN := hbN) (p0 := p0) (v0 := v0) (hstart := hstart)
    (hread := hread) (hmargin := hmargin) (hQ := hQ) (hfinish := hfinish)
    (hfailure := hfailure)

end
end MindFormal


/-! L39b: L39's complete public clauses and their S303 scope readings. -/

noncomputable section
namespace MindFormal
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option linter.style.longLine false
set_option linter.style.whitespace false

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.1; ORDER L39, installed by L39b. examination can increase a thought's activity advantage while
reward, costs and learning gain change, under the complete growth and rival margins.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The exact EW5 allowance and EW6 moving-rival bills bound both actual finite advantages; positive
numerical margins give strict increases, and primitive release-score tests derive all native IV
renewals.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `rival`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_noise`,
`h_positive`, `targetCap`, `rivalWrite`, `nx`, `nw`, `hnx`, `h_target_rival`, `h_write_rival`,
`h_rival_noise`, `h_qual`, `h_wins`.

The EW4 domain is the entire moving coordinate rectangle. `h_dx,h_dw` are its integrated
coordinate-section inequalities, including the full signed gain derivative rather than a frozen
gain. `h_base,h_caps,h_noise,h_positive` are the moving base costs, upper caps, common-origin
excursion and strict lower-face conditions. The exact EW5 allowance is `(max ex ew*t +
varpi*(1+B*t))*exp(B*t)`, `B = max (m1+g1) (m2+g2)`. The rival target, full rival writer and noise
caps give exactly the two EW6 bills. `h_qual,h_wins` are the entry's primitive
awareness/threshold/priority tests at grid times, not supplied focuses or releases; induction
derives each actual release and IV event. The two finite advantages have separate numerical
positivity tests; one is not inferred from the other.

S303 scope: EW4–EW6 derive the finite activity advantage on the original own-noise run; actual gain,
rewards, costs and rivals move. Keep the full coordinate enclosure, rival/noise bills and separate
positive activity margin.

Source proof: MindFormal.movingExamination_native_advantages. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 1]
theorem result_04_34_clause_1_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (rival : Fin N) (targetCap rivalWrite nx nw : ℝ)
    (hnx : 0 ≤ nx)
    (h_target_rival : ∀ t ∈ Icc 0 H, (E.supportHistory ω).target rival t ≤ targetCap)
    (h_write_rival : ∀ t ∈ Icc 0 H,
      assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (rival,j)) ≤ rivalWrite)
    (h_rival_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl rival))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (rival,j))| ≤ nw)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H → ∀ d, d ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d →
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d <
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i) :
    let G := E.supportHistory ω
    let error := fun t ↦ (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
    let ax := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      error t-(targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival)
    let aw := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error t-(rivalWrite*t+nw)
    (∀ t ∈ Icc 0 H,
      ax t ≤ (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) ∧
      aw t ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) ∧
      (0 < ax t → G.x 0 i-G.x 0 rival < G.x t i-G.x t rival) ∧
      (0 < aw t → G.W 0 i j-G.W 0 rival j < G.W t i j-G.W t rival j)) ∧
    (∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      (G.native H true).release k = (k : ℝ)*E.mind.pause true ∧
      E.supportRecord ⟨H,hH⟩ true k ω = ((k : ℝ)*E.mind.pause true,Sum.inl i)) := by
  exact @movingExamination_native_advantages Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_noise h_positive
    rival targetCap rivalWrite nx nw hnx h_target_rival h_write_rival h_rival_noise h_qual h_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.2; ORDER L39, installed by L39b. examination can increase its cue-link advantage while reward,
costs and learning gain change, under the separate complete write margins.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The exact EW5 allowance and EW6 moving-rival bills bound both actual finite advantages; positive
numerical margins give strict increases, and primitive release-score tests derive all native IV
renewals.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `rival`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_noise`,
`h_positive`, `targetCap`, `rivalWrite`, `nx`, `nw`, `hnx`, `h_target_rival`, `h_write_rival`,
`h_rival_noise`, `h_qual`, `h_wins`.

The EW4 domain is the entire moving coordinate rectangle. `h_dx,h_dw` are its integrated
coordinate-section inequalities, including the full signed gain derivative rather than a frozen
gain. `h_base,h_caps,h_noise,h_positive` are the moving base costs, upper caps, common-origin
excursion and strict lower-face conditions. The exact EW5 allowance is `(max ex ew*t +
varpi*(1+B*t))*exp(B*t)`, `B = max (m1+g1) (m2+g2)`. The rival target, full rival writer and noise
caps give exactly the two EW6 bills. `h_qual,h_wins` are the entry's primitive
awareness/threshold/priority tests at grid times, not supplied focuses or releases; induction
derives each actual release and IV event. The two finite advantages have separate numerical
positivity tests; one is not inferred from the other.

S303 scope: EW4–EW6 derive the cue-link advantage under its separate complete writer/rival margin;
retain both native writers, actual gain and innovations, rather than infer a link advantage from an
activity advantage.

Source proof: MindFormal.movingExamination_native_advantages. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 2]
theorem result_04_34_clause_2_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (rival : Fin N) (targetCap rivalWrite nx nw : ℝ)
    (hnx : 0 ≤ nx)
    (h_target_rival : ∀ t ∈ Icc 0 H, (E.supportHistory ω).target rival t ≤ targetCap)
    (h_write_rival : ∀ t ∈ Icc 0 H,
      assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (rival,j)) ≤ rivalWrite)
    (h_rival_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl rival))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (rival,j))| ≤ nw)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H → ∀ d, d ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d →
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d <
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i) :
    let G := E.supportHistory ω
    let error := fun t ↦ (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
    let ax := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      error t-(targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival)
    let aw := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error t-(rivalWrite*t+nw)
    (∀ t ∈ Icc 0 H,
      ax t ≤ (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) ∧
      aw t ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) ∧
      (0 < ax t → G.x 0 i-G.x 0 rival < G.x t i-G.x t rival) ∧
      (0 < aw t → G.W 0 i j-G.W 0 rival j < G.W t i j-G.W t rival j)) ∧
    (∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      (G.native H true).release k = (k : ℝ)*E.mind.pause true ∧
      E.supportRecord ⟨H,hH⟩ true k ω = ((k : ℝ)*E.mind.pause true,Sum.inl i)) := by
  exact @movingExamination_native_advantages Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_noise h_positive
    rival targetCap rivalWrite nx nw hnx h_target_rival h_write_rival h_rival_noise h_qual h_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.9; ORDER L39, installed by L39b. EW3 gives the complete growth derivatives on their smooth
coordinate branches, including the signed surprise term.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

All four EW3 coordinate derivatives hold together on the smooth nonzero-surprise branch, including
the signed Frechet gain term and zero direct relation partial.

P: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `i`, `j`, `dM`, `[Finite T]`, `[Fintype Λ]`.

E: `hM`, `h_surprise`.

`hM` is Frechet differentiability of the admitted gain at the full absolute-surprise bank;
`h_surprise` excludes zero coordinates only on this smooth branch. The four derivatives are the two
activity partials of growth/writer, the direct zero gain partial with respect to the relation, and
the full negative direct writer partial. Both writers, presence-rate derivative and the signed
surprise term remain. The coordinate section is used only for a partial derivative, not to hold any
native state part.

S303 scope: All four EW3 smooth-branch derivatives retain the gain differential and signed surprise
term. Nonzero residual coordinates and gain differentiability are branch conditions, not a frozen
native trajectory.

Source proof: MindFormal.movingExamination_complete_derivatives. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 9]
theorem result_04_34_clause_9_l39
    {N n : ℕ} {T Λ : Type*} [Finite T] [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (dM : (T → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain dM (fun a b ↦ |assembledResidual d u s a b|))
    (h_surprise : ∀ a b, assembledResidual d u s a b ≠ 0) :
    (HasDerivAt (fun x ↦ d.gain (fun a b ↦
      |assembledResidual d u (examinationActivitySection s i x) a b|))
      (dM (fun a b ↦ (SignType.sign (assembledResidual d u s a b) : ℝ)*
        examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i)) ∧
    (HasDerivAt (fun x ↦ assembledDrift d u q (examinationActivitySection s i x) (.inl (i,j)))
      (currentGain d u s*(d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
        (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i)+
        structuralBracket d u q s i j*dM (fun a b ↦
          (SignType.sign (assembledResidual d u s a b) : ℝ)*
            examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i)) ∧
    (HasDerivAt (fun w ↦ currentGain d u (examinationRelationSection s i j w)) 0 (mindRelation s i j) ∧
    HasDerivAt (fun w ↦ assembledDrift d u q (examinationRelationSection s i j w) (.inl (i,j)))
      (-currentGain d u s*((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+
        d.β*mindActivity s i)) (mindRelation s i j)) := by
  exact @movingExamination_complete_derivatives N n T Λ _ _ d u q s i j dM hM h_surprise

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.10; ORDER L39, installed by L39b. EW4-EW6 protect a finite activity increase under their
derivative, moving-rival and native-return conditions.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The exact EW5 allowance and EW6 moving-rival bills bound both actual finite advantages; positive
numerical margins give strict increases, and primitive release-score tests derive all native IV
renewals.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `rival`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_noise`,
`h_positive`, `targetCap`, `rivalWrite`, `nx`, `nw`, `hnx`, `h_target_rival`, `h_write_rival`,
`h_rival_noise`, `h_qual`, `h_wins`.

The EW4 domain is the entire moving coordinate rectangle. `h_dx,h_dw` are its integrated
coordinate-section inequalities, including the full signed gain derivative rather than a frozen
gain. `h_base,h_caps,h_noise,h_positive` are the moving base costs, upper caps, common-origin
excursion and strict lower-face conditions. The exact EW5 allowance is `(max ex ew*t +
varpi*(1+B*t))*exp(B*t)`, `B = max (m1+g1) (m2+g2)`. The rival target, full rival writer and noise
caps give exactly the two EW6 bills. `h_qual,h_wins` are the entry's primitive
awareness/threshold/priority tests at grid times, not supplied focuses or releases; induction
derives each actual release and IV event. The two finite advantages have separate numerical
positivity tests; one is not inferred from the other.

S303 scope: The EW5 allowance and EW6 rival bill protect an actual finite activity increase; native
IV records/releases follow from qualification and strict priority at renewal times, not supplied
events.

Source proof: MindFormal.movingExamination_native_advantages. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 10]
theorem result_04_34_clause_10_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (rival : Fin N) (targetCap rivalWrite nx nw : ℝ)
    (hnx : 0 ≤ nx)
    (h_target_rival : ∀ t ∈ Icc 0 H, (E.supportHistory ω).target rival t ≤ targetCap)
    (h_write_rival : ∀ t ∈ Icc 0 H,
      assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (rival,j)) ≤ rivalWrite)
    (h_rival_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl rival))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (rival,j))| ≤ nw)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H → ∀ d, d ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d →
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d <
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i) :
    let G := E.supportHistory ω
    let error := fun t ↦ (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
    let ax := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      error t-(targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival)
    let aw := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error t-(rivalWrite*t+nw)
    (∀ t ∈ Icc 0 H,
      ax t ≤ (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) ∧
      aw t ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) ∧
      (0 < ax t → G.x 0 i-G.x 0 rival < G.x t i-G.x t rival) ∧
      (0 < aw t → G.W 0 i j-G.W 0 rival j < G.W t i j-G.W t rival j)) ∧
    (∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      (G.native H true).release k = (k : ℝ)*E.mind.pause true ∧
      E.supportRecord ⟨H,hH⟩ true k ω = ((k : ℝ)*E.mind.pause true,Sum.inl i)) := by
  exact @movingExamination_native_advantages Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_noise h_positive
    rival targetCap rivalWrite nx nw hnx h_target_rival h_write_rival h_rival_noise h_qual h_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.11; ORDER L39, installed by L39b. EW4-EW6 protect a finite cue-link increase under their
complete write, enclosure and margin conditions.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The exact EW5 allowance and EW6 moving-rival bills bound both actual finite advantages; positive
numerical margins give strict increases, and primitive release-score tests derive all native IV
renewals.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `rival`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_noise`,
`h_positive`, `targetCap`, `rivalWrite`, `nx`, `nw`, `hnx`, `h_target_rival`, `h_write_rival`,
`h_rival_noise`, `h_qual`, `h_wins`.

The EW4 domain is the entire moving coordinate rectangle. `h_dx,h_dw` are its integrated
coordinate-section inequalities, including the full signed gain derivative rather than a frozen
gain. `h_base,h_caps,h_noise,h_positive` are the moving base costs, upper caps, common-origin
excursion and strict lower-face conditions. The exact EW5 allowance is `(max ex ew*t +
varpi*(1+B*t))*exp(B*t)`, `B = max (m1+g1) (m2+g2)`. The rival target, full rival writer and noise
caps give exactly the two EW6 bills. `h_qual,h_wins` are the entry's primitive
awareness/threshold/priority tests at grid times, not supplied focuses or releases; induction
derives each actual release and IV event. The two finite advantages have separate numerical
positivity tests; one is not inferred from the other.

S303 scope: The separate EW5/EW6 complete write margin protects a finite cue-link increase, with the
moving rival and the same derived native renewal clock. Preserve the printed error constants.

Source proof: MindFormal.movingExamination_native_advantages. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 11]
theorem result_04_34_clause_11_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (rival : Fin N) (targetCap rivalWrite nx nw : ℝ)
    (hnx : 0 ≤ nx)
    (h_target_rival : ∀ t ∈ Icc 0 H, (E.supportHistory ω).target rival t ≤ targetCap)
    (h_write_rival : ∀ t ∈ Icc 0 H,
      assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (rival,j)) ≤ rivalWrite)
    (h_rival_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl rival))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (rival,j))| ≤ nw)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H → ∀ d, d ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d →
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d <
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i) :
    let G := E.supportHistory ω
    let error := fun t ↦ (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
    let ax := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      error t-(targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival)
    let aw := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error t-(rivalWrite*t+nw)
    (∀ t ∈ Icc 0 H,
      ax t ≤ (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) ∧
      aw t ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) ∧
      (0 < ax t → G.x 0 i-G.x 0 rival < G.x t i-G.x t rival) ∧
      (0 < aw t → G.W 0 i j-G.W 0 rival j < G.W t i j-G.W t rival j)) ∧
    (∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      (G.native H true).release k = (k : ℝ)*E.mind.pause true ∧
      E.supportRecord ⟨H,hH⟩ true k ω = ((k : ℝ)*E.mind.pause true,Sum.inl i)) := by
  exact @movingExamination_native_advantages Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_noise h_positive
    rival targetCap rivalWrite nx nw hnx h_target_rival h_write_rival h_rival_noise h_qual h_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.12; ORDER L39, installed by L39b. EW8 is the complete whole-mind drift-balance identity.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The entire zero-drift condition is equivalent to the activity and trace balances, unique active-row
quotient, undivided inactive row and all element/horizon value balances.

P: `N`, `n`, `T`, `Λ`, `J`, `I`, `A`, `u`, `q`, `s`, `[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `hs`.

`A` is the existing admission of `I`; `hs` is physicality of the whole state. The iff includes every
activity and trace balance, the full active-row quotient where the receiver is positive, its
undivided inactive-row equation and every element/horizon value balance. It does not call a
two-coordinate eigenvalue a whole-mind stability test.

S303 scope: EW8 is an iff for the complete assembled drift: normalized activity, D4, active-row
quotient, undivided inactive rows, and every value coordinate. It is an instantaneous balance, not a
stationary-law claim.

Source proof: MindFormal.movingExamination_whole_balance. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 12]
theorem result_04_34_clause_12_l39
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i, 0 < mindActivity s i → ∀ j, mindRelation s i j =
        ((1-I.β)*I.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i)/
          (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)*I.presence (mindTrace s j)) ∧
      (∀ i, mindActivity s i = 0 → ∀ j, I.presence (mindTrace s j)*
        (I.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l) = 0) ∧
      (∀ i b a, I.presence (mindTrace s i)*I.response
        (fun b' ↦ I.drift.reward u b'-∑ j,I.presence (mindTrace s j)/I.τ a*mindValue s j b' a) b = 0) := by
  exact @movingExamination_whole_balance N n T Λ J _ _ _ I A u q s hs

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.14; ORDER L39, installed by L39b. delivered value enters return-ending forcing element by
element in EW10-EW12.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The full native value equation retains each delivered element and every other content in its exact
forcing, with the actual cumulative innovation after arbitrary focus and act changes.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `b`, `a`, `t`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `h_identity`, `ht`.

`h_identity` is the elementwise identity shape explicitly allowed by EW10. The exact equation on
every nonnegative endpoint retains each delivered coordinate and the complete sum over all other
contents, with their evolving presence derivatives and values. The support history supplies the
actual cumulative state-dependent innovation and native attention/act changes.

S303 scope: Under the named elementwise identity response, the actual EW10 integral retains
delivered reward, the complete other-value forecast, and the realized innovation. Delivery is not
silently set to zero.

Source proof: MindFormal.movingExamination_value_forcing_on_own_run. This declaration has the
helper's complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 14]
theorem result_04_34_clause_14_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, E.mind.drift.response δ = δ) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    G.v t i b a = G.v 0 i b a +
      (∫ z in (0 : ℝ)..t,
        G.data.η b * (G.p z i * assembledPresenceRate G.data (G.state z) i -
          G.p z i ^ 2 / G.data.τ a) * G.v z i b a +
        G.data.η b * G.p z i * (G.data.reward (G.input z) b +
          ∑ j ∈ Finset.univ.erase i,
            (assembledPresenceRate G.data (G.state z) j - G.p z j / G.data.τ a) *
              G.v z j b a)) + G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) := by
  exact @movingExamination_value_forcing_on_own_run Ω _ N n T Λ J _ _ _ E ω i b a h_identity t ht

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.15; ORDER L39, installed by L39b. the values of other present thoughts also enter that
return-ending forcing element by element.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The full native value equation retains each delivered element and every other content in its exact
forcing, with the actual cumulative innovation after arbitrary focus and act changes.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `b`, `a`, `t`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `h_identity`, `ht`.

`h_identity` is the elementwise identity shape explicitly allowed by EW10. The exact equation on
every nonnegative endpoint retains each delivered coordinate and the complete sum over all other
contents, with their evolving presence derivatives and values. The support history supplies the
actual cumulative state-dependent innovation and native attention/act changes.

S303 scope: The same identity retains every other present thought's value and presence derivative
element by element, including the selected value's presence term; it does not freeze the other value
banks.

Source proof: MindFormal.movingExamination_value_forcing_on_own_run. This declaration has the
helper's complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 15]
theorem result_04_34_clause_15_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, E.mind.drift.response δ = δ) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    G.v t i b a = G.v 0 i b a +
      (∫ z in (0 : ℝ)..t,
        G.data.η b * (G.p z i * assembledPresenceRate G.data (G.state z) i -
          G.p z i ^ 2 / G.data.τ a) * G.v z i b a +
        G.data.η b * G.p z i * (G.data.reward (G.input z) b +
          ∑ j ∈ Finset.univ.erase i,
            (assembledPresenceRate G.data (G.state z) j - G.p z j / G.data.τ a) *
              G.v z j b a)) + G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) := by
  exact @movingExamination_value_forcing_on_own_run Ω _ N n T Λ J _ _ _ E ω i b a h_identity t ht

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.16; ORDER L39, installed by L39b. under EW10-EW12's elementwise identity-response and interval
conditions, sufficient finite return-stopping times remain valid after focus changes.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

EW11 gives the full vector value allowance; the EW12 positive-gap and exposure tests derive the
explicit sufficient clock, every later IV exclusion and final pulse expiry through H.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `l`, `chi`, `H`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `delivery`, `other`, `noise`, `pp`, `xp`, `eps`, `dstar`, `h_identity`, `h_presence_shape`,
`h_score`, `h_eps`, `h_rate`, `h_rates`, `h_presence`, `h_activity`, `h_delivery`, `h_other`,
`h_noise`.

The identity response, linear presence shape and complete affine attention shape are explicit named
entry conditions. `h_presence,h_activity,h_delivery,h_other,h_noise` bound the whole post-selection
interval, not just initial other values and not merely the time before a missed return. `h_rates`
bounds each nonzero signed read coefficient's damping rate below by `dstar`. The computed
`A,R,V,D,Q,finish` keep all value elements/horizons and the full forcing/noise allowance. The
conclusion requires positive initial presence, 0 < D < V, Q < (G.p 0 i)^2/(2*G.data.rate l), and
finish + G.pause true < H. D4 gives the native exposure lower bound; EW11 then gives the score
margin, every later IV return is excluded and the last half-open pulse expires. No future focus or
ending property is supplied.

S303 scope: EW11's full value bank and EW12's exposure bound exclude every later native IV return
and bound pulse expiry through H under the stated interval/noise/dose tests. Linear presence is a
shape condition; future focus is not held.

Source proof: MindFormal.movingExamination_native_ending. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 16]
theorem result_04_34_clause_16_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (l : Λ)
    (chi : Fin n → T → ℝ) (delivery : Fin n → ℝ) (other noise : Fin n → T → ℝ)
    {H pp xp eps dstar : ℝ}
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    (h_presence_shape : ∀ r, 0 ≤ r → E.mind.drift.presence r = r l)
    (h_score : ∀ z : NativeReadState n T,
      E.mind.reads.attention z = (z.val.1 : ℝ)+∑ b,∑ a,chi b a*z.val.2 b a)
    (h_eps : 0 < eps) (h_rate : 0 < dstar)
    (h_rates : ∀ b a, chi b a ≠ 0 → dstar ≤ E.mind.drift.η b/E.mind.drift.τ a)
    (h_presence : ∀ s ∈ Icc 0 H, (E.supportHistory ω).p s i ≤ pp)
    (h_activity : ∀ s ∈ Icc 0 H, (E.supportHistory ω).x s i ≤ xp)
    (h_delivery : ∀ b s, s ∈ Icc 0 H → |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery b)
    (h_other : ∀ b a s, s ∈ Icc 0 H → |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other b a)
    (h_noise : ∀ b a s, s ∈ Icc 0 H → |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise b a) :
    let G := E.supportHistory ω
    let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
    let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
      (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
    let V := ∑ b,∑ a,|chi b a| *A b a
    let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
    let Q := Real.log (V/D)/dstar
    let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
    0 < G.p 0 i → 0 < D → D < V → Q < G.p 0 i^2/(2*G.data.rate l) →
      finish+G.pause true < H →
      (∀ t ∈ Icc finish H, G.reads.attention (physicalReadState i (G.realPath t)) ≤
        G.reads.attentionBar-eps) ∧
      (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i = 0) := by
  exact @movingExamination_native_ending Ω _ N n T Λ J _ _ _ E ω i l chi delivery other noise H pp
    xp eps dstar h_identity h_presence_shape h_score h_eps h_rate h_rates h_presence h_activity
    h_delivery h_other h_noise

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.17; ORDER L39, installed by L39b. EW13 gives the explicit delivered-value reference under its
individually named holds, including the linear-presence hold where logarithmic exposure time is
used.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

EW13 is evaluated for every element and horizon, including residuals, derivatives, perpendicular
retention, the signed multi-rate score and exact one-contributing-rate logarithmic crossing.

P: `N`, `n`, `T`, `C`, `v0`, `eta`, `tau`, `delivery`, `chi`, `activity`, `i`, `[Fintype T]`.

E: `hC`, `h_tau`.

`C,v0,eta,tau,delivery,chi,activity` specify only EW13's explicitly held reference; `hC,h_tau` are
its nonzero presence and positive horizons. Every bank coordinate, actual residual and perpendicular
component is evaluated. In the final branch, the nonzero coefficients must have one contributing
rate, that rate is positive, and the bar lies strictly between limiting and initial scores. These
are the named crossing conditions, not assumed equality of a native trajectory to a scalar curve.
Several signed rates retain the explicit sum without a universal logarithmic inverse.

S303 scope: EW13 evaluates the complete signed delivered-value reference under individually named
held activity/presence/delivery conditions. Keep every signed rate; the logarithmic crossing
requires the explicit single-contributing-rate and strict crossing conditions.

Source proof: MindFormal.movingExamination_complete_reference. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 17]
theorem result_04_34_clause_17_l39 {N n : ℕ} {T : Type*} [Fintype T]
    (C : Fin N → ℝ) (v0 : Fin N → Fin n → T → ℝ)
    (eta : Fin n → ℝ) (tau : T → ℝ) (delivery : Fin n → ℝ)
    (chi : Fin n → T → ℝ) (activity : ℝ) (i : Fin N)
    (hC : 0 < ∑ j,C j^2) (h_tau : ∀ a, 0 < tau a) :
    (∀ b alpha, (∀ i, deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) 0 i = (fun j ↦ v0 j b alpha) i) ∧
    (∀ t, (delivery b)-(∑ j,C j*deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j)/(tau alpha) =
      ((delivery b)-(∑ j,C j*(fun j ↦ v0 j b alpha) j)/(tau alpha))*Real.exp (-((eta b)*(∑ j,C j^2)/(tau alpha))*t)) ∧
    (∀ i t, HasDerivAt (fun t ↦ deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t i)
      ((eta b)*C i*((delivery b)-(∑ j,C j*deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j)/(tau alpha))) t) ∧
    (∀ a : Fin N → ℝ, (∑ j,a j*C j) = 0 → ∀ t,
      (∑ j,a j*(deliveredReferenceBank C (fun j ↦ v0 j b alpha) (eta b) (tau alpha) (delivery b) t j-(fun j ↦ v0 j b alpha) j)) = 0)) ∧
    (∀ t, activity+∑ b,∑ a,chi b a*deliveredReferenceBank C (fun j ↦ v0 j b a)
      (eta b) (tau a) (delivery b) t i =
    (activity+∑ b,∑ a,chi b a*(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))+
    ∑ b,∑ a,chi b a*(v0 i b a-(v0 i b a+
      tau a*C i/(∑ j,C j^2)*(delivery b-(∑ j,C j*v0 j b a)/tau a)))*
        Real.exp (-(eta b*(∑ j,C j^2)/tau a)*t)) ∧
    (∀ rate : ℝ, (∀ b a, chi b a ≠ 0 → eta b*(∑ j,C j^2)/tau a = rate) → 0 < rate →
      let Y0 := activity+∑ b,∑ a,chi b a*v0 i b a
      let Yinf := activity+∑ b,∑ a,chi b a*deliveredReferenceLimit C (fun j ↦ v0 j b a) (tau a) (delivery b) i
      ∀ bar : ℝ, bar < Y0 → Yinf < bar →
      let tstar := Real.log ((Y0-Yinf)/(bar-Yinf))/rate
      0 < tstar ∧
      (∀ t : ℝ, bar ≤ deliveredReferenceScore C v0 eta tau delivery chi activity i t ↔ t ≤ tstar) ∧
      deliveredReferenceScore C v0 eta tau delivery chi activity i tstar = bar) := by
  exact @movingExamination_complete_reference N n T _ C v0 eta tau delivery chi activity i hC h_tau

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.18; ORDER L39, installed by L39b. EW13's stated reference family includes cases that never
lose qualification.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

An explicit admitted instance has a positive-delivery EW13 reference whose decreasing
value-sensitive score stays above its admitted attention bar for every nonnegative time; its gain
function is nonconstant.

P: none; the admitted witness is constructed.

E: none.

No witness is supplied. An admitted instance is constructed from rational data with interior
binding, nonzero learning/value rates, genuinely value-sensitive reads and nonconstant gain. Its
complete EW13 reference uses positive delivery and a decreasing score which remains strictly above
its actual admitted attention bar for every nonnegative time. No actual-run persistence or native
priority is claimed without the entry's separate awareness and rival margins.

S303 scope: The admitted rational-data witness has positive delivery and a reference score above its
actual attention bar at every nonnegative time, with nonconstant gain available. This is reference
qualification, not an unconditional native persistence event.

Source proof: MindFormal.movingExamination_reference_family_persistence. This declaration has the
helper's complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 18]
theorem result_04_34_clause_18_l39 :
    ∃ I : EquationInstance 3 1 Unit Unit Unit,
      InstanceAdmission I ∧
      (let C : Fin 3 → ℝ := fun _ ↦ 1/4
       let v0 : Fin 3 → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 2
       let u : Fin 3 → ℝ := fun _ ↦ 1/4
       (∀ r : Fin 3, I.presence (fun _ ↦ 1/4) = C r) ∧
       (∀ t : ℝ, 0 ≤ t → I.reads.attentionBar <
         deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
           (fun _ _ ↦ 1) (1/4) 0 t) ∧
       I.gain (fun _ _ ↦ (3/4 : ℝ)) ≠ I.gain 0) := by
  exact @movingExamination_reference_family_persistence

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.19; ORDER L39, installed by L39b. a retained wrong link changes the first answer under
EW15-EW17's complete value-sensitive response, actual-release and earlier-answer-exclusion test.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The complete EW4 growth and retention margin derive a wrong link above need; the entry's general
value-sensitive output-score test derives every prior nonanswer, actual release and the first wrong
native answer, excluding earlier eligible answers.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `H`, `K`, `label`, `L`, `U`, `answers`, `wrong`, `cue`,
`tex`, `[MeasurableSpace Ω]`, `[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `F`, `nw`, `need`, `htex`, `hF`, `h_wrong`, `h_answer`, `h_nonanswer`, `h_read`, `h_windows`,
`h_before`, `h_qual`, `h_rivals`, `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`,
`varpi`, `chi`, `hxs`, `hm1`, `hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`,
`h_base`, `h_noise_growth`, `h_positive`, `h_retention`, `h_noise`, `h_linkmargin`.

This is EW1.9's explicitly allowed general-O test. The finite nonanswer prefix may contain
examination and transition acts and their sensory returns. `h_windows,h_before,h_qual,h_rivals`
concern primitive full output scores and output masks, including every eligible output; they do not
assume a native act, release or certificate conclusion. `h_wrong,h_answer,h_nonanswer` declare the
question's labels. `h_read` separates examination from search. The full EW4 comparison, retention
drift and common-origin relation innovation derive a retained link above `need`; the native prefix
and next-release recursion derive the actual first wrong answer and every preceding nonanswer. The
actual earliest-event property excludes all earlier eligible answers. The evaluated affine branch is
additionally derived in `Ch04/EvaluatedAnswer.lean`: `examination_retained_link_targets` evaluates
EW15 with both pool maxima and the positive-range inverse; `examination_retained_link_duration`
proves EW16's logarithmic sufficient duration; `examination_affine_answer_deadline` proves EW17
after an arbitrary later cut with the sharp `2*varpi` lower cost;
`examination_affine_rival_exclusion` derives its `4*varpi` rival ceiling. Those helper conclusions
discharge the general score tests; an activity-only score, an assumed actual release and an assumed
wrong answer are never substituted. Numerical read helpers are not individually tagged as if they
were the entire native clause.

S303 scope: The full retained-link/retention bound and primitive general-O score tests derive the
first wrong native answer, actual releases and all earlier-answer exclusions. The source permits
general O; the EW15–EW17 evaluated target, duration and sharp bound helpers are also present.

Source proof: MindFormal.movingExamination_first_answer. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 19]
theorem result_04_34_clause_19_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (K : ℕ) (label : ℕ → Fin N) (L U : ℕ → ℝ) (answers : Finset (Fin N))
    (wrong cue : Fin N)
    {tex F nw need : ℝ}
    (htex : 0 ≤ tex) (hF : 0 ≤ F)
    (h_wrong : label K = wrong) (h_answer : wrong ∈ answers)
    (h_nonanswer : ∀ k < K, label k ∉ answers)
    (h_read : tex ≤ L K)
    (h_windows : ∀ k ≤ K,
      examinationReleaseUpper U (E.mind.pause false) k ≤ L k ∧ L k ≤ U k ∧ U k ≤ H)
    (h_before : ∀ k ≤ K, ∀ t, examinationReleaseLower L (E.mind.pause false) k ≤ t → t < L k →
      ∀ d, (E.supportHistory ω).reads.outputs d = true →
        (E.supportHistory ω).reads.output (physicalReadState d ((E.supportHistory ω).realPath t)) <
          (E.supportHistory ω).reads.actionBar)
    (h_qual : ∀ k ≤ K, (E.supportHistory ω).reads.outputs (label k) = true ∧
      (E.supportHistory ω).reads.actionBar ≤
        (E.supportHistory ω).reads.output (physicalReadState (label k) ((E.supportHistory ω).realPath (U k))))
    (h_rivals : ∀ k ≤ K, ∀ t ∈ Icc (L k) (U k), ∀ d, d ≠ label k →
      (E.supportHistory ω).reads.outputs d = true →
        (E.supportHistory ω).reads.output (physicalReadState d ((E.supportHistory ω).realPath t)) <
          (E.supportHistory ω).reads.actionBar)
    {xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 wrong-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 wrong cue-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 tex, (E.supportHistory ω).x t wrong ≤ xm ∧
      (E.supportHistory ω).W t wrong cue ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 tex, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inr (.inl wrong))-
        examinationSection (E.supportHistory ω) wrong cue t xs w (.inr (.inl wrong))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inl (wrong,cue))-
        examinationSection (E.supportHistory ω) wrong cue t xs w (.inl (wrong,cue))))
    (h_dw : ∀ t ∈ Icc 0 tex, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inr (.inl wrong))-
        examinationSection (E.supportHistory ω) wrong cue t x ws (.inr (.inl wrong))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) wrong cue t x w (.inl (wrong,cue))-
        examinationSection (E.supportHistory ω) wrong cue t x ws (.inl (wrong,cue))))
    (h_base : ∀ t ∈ Icc 0 tex,
      -ex ≤ examinationSection (E.supportHistory ω) wrong cue t xs ws (.inr (.inl wrong)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) wrong cue t xs ws (.inl (wrong,cue)))
    (h_noise_growth : ∀ t ∈ Icc 0 tex,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl wrong))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (wrong,cue))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 tex,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (h_retention : ∀ s ∈ Icc tex (U K),
      -F ≤ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (wrong,cue)))
    (h_noise : ∀ s ∈ Icc tex (U K), |(E.supportHistory ω).driver s.toNNReal (.inl (wrong,cue))| ≤ nw)
    (h_linkmargin : need < ws+chi*Real.exp (growthRate m1 m2 g1 g2*tex)-
      (max ex ew*tex+varpi*(1+max (m1+g1) (m2+g2)*tex))*Real.exp (max (m1+g1) (m2+g2)*tex)-
        F*(U K-tex)-2*nw) :
    (∀ k < K, ∃ t ∈ Icc (L k) (U k),
      E.supportRecord H false k ω = (t,Sum.inl (label k)) ∧ label k ∉ answers) ∧
    examinationReleaseLower L (E.mind.pause false) K ≤ ((E.supportHistory ω).native H false).release K ∧
    ((E.supportHistory ω).native H false).release K ≤ examinationReleaseUpper U (E.mind.pause false) K ∧
    ∃ t ∈ Icc (L K) (U K),
      E.supportRecord H false K ω = (t,Sum.inl wrong) ∧ wrong ∈ answers ∧
      need < (E.supportHistory ω).W t wrong cue ∧
      (∀ k < K, ∀ s d, E.supportRecord H false k ω = (s,Sum.inl d) → d ∉ answers) ∧
      (∀ s, ((E.supportHistory ω).native H false).release K ≤ s → s < t →
        ∀ d, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath s) d < 0) := by
  exact @movingExamination_first_answer Ω _ N n T Λ J _ _ _ E ω H K label L U answers wrong cue tex
    F nw need htex hF h_wrong h_answer h_nonanswer h_read h_windows h_before h_qual h_rivals xs ws
    xm wm m1 m2 g1 g2 ex ew varpi chi hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base
    h_noise_growth h_positive h_retention h_noise h_linkmargin

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.21; ORDER L39, installed by L39b. falling value can exclude returns while activity still grows
under the separate return and growth margins.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

One actual native initial return is derived, then the independent EW12 exclusion and EW5
activity/link lower bounds hold together; separate positive margins certify continued finite
increases after exclusion.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `l`, `chi`, `[MeasurableSpace Ω]`,
`[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi0`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_growth_noise`,
`h_positive`, `delivery`, `other`, `noise`, `pp`, `xp`, `eps`, `dstar`, `h_identity`,
`h_presence_shape`, `h_score`, `h_eps`, `h_rate`, `h_rates`, `h_presence`, `h_activity`,
`h_delivery`, `h_other`, `h_noise`, `h_initial_qual`, `h_initial_wins`.

The moving-growth and ending inventories are retained independently. `h_initial_qual,h_initial_wins`
are primitive IV tests at zero, from which the initial native event is derived. EW12 excludes later
returns, while EW5 separately bounds both evolving growth coordinates. The final two implications
compare the actual coordinate's movement at an earlier post-ending time with its later certified
lower bound; when the corresponding separate margin holds, that coordinate strictly increases after
returns are excluded. No renewal through the ending clock is assumed, and the ending bound is not
treated as a lower guaranteed examination duration.

S303 scope: EW12 return exclusion and EW5 activity growth are retained separately; the explicit
later-versus-earlier finite activity margin proves post-exclusion growth. Do not assume continued
renewals through the ending clock.

Source proof: MindFormal.movingExamination_ending_with_growth. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 21]
theorem result_04_34_clause_21_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi0 : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi0*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi0)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_growth_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (l : Λ)
    (chi : Fin n → T → ℝ) (delivery : Fin n → ℝ) (other noise : Fin n → T → ℝ)
    {pp xp eps dstar : ℝ}
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    (h_presence_shape : ∀ r, 0 ≤ r → E.mind.drift.presence r = r l)
    (h_score : ∀ z : NativeReadState n T,
      E.mind.reads.attention z = (z.val.1 : ℝ)+∑ b,∑ a,chi b a*z.val.2 b a)
    (h_eps : 0 < eps) (h_rate : 0 < dstar)
    (h_rates : ∀ b a, chi b a ≠ 0 → dstar ≤ E.mind.drift.η b/E.mind.drift.τ a)
    (h_presence : ∀ s ∈ Icc 0 H, (E.supportHistory ω).p s i ≤ pp)
    (h_activity : ∀ s ∈ Icc 0 H, (E.supportHistory ω).x s i ≤ xp)
    (h_delivery : ∀ b s, s ∈ Icc 0 H → |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery b)
    (h_other : ∀ b a s, s ∈ Icc 0 H → |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other b a)
    (h_noise : ∀ b a s, s ∈ Icc 0 H → |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise b a)
    (h_initial_qual : 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) i)
    (h_initial_wins : ∀ d, d ≠ i → 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) d →
      (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) d <
        (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) i) :
    let G := E.supportHistory ω
    let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
    let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
      (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
    let V := ∑ b,∑ a,|chi b a| *A b a
    let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
    let Q := Real.log (V/D)/dstar
    let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
    0 < G.p 0 i → 0 < D → D < V → Q < G.p 0 i^2/(2*G.data.rate l) →
      finish+G.pause true < H →
      ((∀ t ∈ Icc finish H, G.reads.attention (physicalReadState i (G.realPath t)) ≤
        G.reads.attentionBar-eps) ∧
      (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i = 0)) ∧
      E.supportRecord ⟨H,hH⟩ true 0 ω = (0,Sum.inl i) ∧
      (∀ t ∈ Icc finish H,
        let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
        let ax := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-error
        let aw := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error
        ax ≤ G.x t i-G.x 0 i ∧ aw ≤ G.W t i j-G.W 0 i j ∧
        (0 < ax → G.x 0 i < G.x t i) ∧ (0 < aw → G.W 0 i j < G.W t i j) ∧
        ∀ s ∈ Icc finish t,
          (G.x s i-G.x 0 i < ax → G.x s i < G.x t i) ∧
          (G.W s i j-G.W 0 i j < aw → G.W s i j < G.W t i j)) := by
  exact @movingExamination_ending_with_growth Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi0 hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_growth_noise
    h_positive l chi delivery other noise pp xp eps dstar h_identity h_presence_shape h_score h_eps
    h_rate h_rates h_presence h_activity h_delivery h_other h_noise h_initial_qual h_initial_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.22; ORDER L39, installed by L39b. falling value can exclude returns while the cue link still
grows under its complete writer margin.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

One actual native initial return is derived, then the independent EW12 exclusion and EW5
activity/link lower bounds hold together; separate positive margins certify continued finite
increases after exclusion.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `H`, `l`, `chi`, `[MeasurableSpace Ω]`,
`[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `xs`, `ws`, `xm`, `wm`, `m1`, `m2`, `g1`, `g2`, `ex`, `ew`, `varpi`, `chi0`, `hH`, `hxs`, `hm1`,
`hm2`, `hg1`, `hg2`, `hex`, `hv`, `h_start`, `h_caps`, `h_dx`, `h_dw`, `h_base`, `h_growth_noise`,
`h_positive`, `delivery`, `other`, `noise`, `pp`, `xp`, `eps`, `dstar`, `h_identity`,
`h_presence_shape`, `h_score`, `h_eps`, `h_rate`, `h_rates`, `h_presence`, `h_activity`,
`h_delivery`, `h_other`, `h_noise`, `h_initial_qual`, `h_initial_wins`.

The moving-growth and ending inventories are retained independently. `h_initial_qual,h_initial_wins`
are primitive IV tests at zero, from which the initial native event is derived. EW12 excludes later
returns, while EW5 separately bounds both evolving growth coordinates. The final two implications
compare the actual coordinate's movement at an earlier post-ending time with its later certified
lower bound; when the corresponding separate margin holds, that coordinate strictly increases after
returns are excluded. No renewal through the ending clock is assumed, and the ending bound is not
treated as a lower guaranteed examination duration.

S303 scope: The analogous separate complete writer margin proves cue-link growth after native
returns are excluded; actual movement at the earlier comparison time is charged. Exclusion alone
does not imply growth.

Source proof: MindFormal.movingExamination_ending_with_growth. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 22]
theorem result_04_34_clause_22_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi0 : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi0*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi0)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_growth_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi0*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (l : Λ)
    (chi : Fin n → T → ℝ) (delivery : Fin n → ℝ) (other noise : Fin n → T → ℝ)
    {pp xp eps dstar : ℝ}
    (h_identity : ∀ δ, E.mind.drift.response δ = δ)
    (h_presence_shape : ∀ r, 0 ≤ r → E.mind.drift.presence r = r l)
    (h_score : ∀ z : NativeReadState n T,
      E.mind.reads.attention z = (z.val.1 : ℝ)+∑ b,∑ a,chi b a*z.val.2 b a)
    (h_eps : 0 < eps) (h_rate : 0 < dstar)
    (h_rates : ∀ b a, chi b a ≠ 0 → dstar ≤ E.mind.drift.η b/E.mind.drift.τ a)
    (h_presence : ∀ s ∈ Icc 0 H, (E.supportHistory ω).p s i ≤ pp)
    (h_activity : ∀ s ∈ Icc 0 H, (E.supportHistory ω).x s i ≤ xp)
    (h_delivery : ∀ b s, s ∈ Icc 0 H → |(E.supportHistory ω).data.reward
      ((E.supportHistory ω).input s) b| ≤ delivery b)
    (h_other : ∀ b a s, s ∈ Icc 0 H → |∑ j ∈ Finset.univ.erase i,
      (assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) j-
        (E.supportHistory ω).p s j/(E.supportHistory ω).data.τ a)*
          (E.supportHistory ω).v s j b a| ≤ other b a)
    (h_noise : ∀ b a s, s ∈ Icc 0 H → |valueInnovation (E.mind.drift.η b)
      (fun z ↦ (E.supportHistory ω).p z i)
      (fun z ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state z) i)
      (fun z ↦ (E.supportHistory ω).driver z.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ noise b a)
    (h_initial_qual : 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) i)
    (h_initial_wins : ∀ d, d ≠ i → 0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath 0) d →
      (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) d <
        (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath 0) i) :
    let G := E.supportHistory ω
    let A := fun b a ↦ Real.exp (G.data.η b*(pp^2-G.p 0 i^2)/2)*|G.v 0 i b a|
    let R := fun b a ↦ Real.exp (G.data.η b*pp^2/2)*
      (G.data.η b*pp*(delivery b+other b a)*H+2*noise b a)
    let V := ∑ b,∑ a,|chi b a| *A b a
    let D := G.reads.attentionBar-eps-xp-∑ b,∑ a,|chi b a| *R b a
    let Q := Real.log (V/D)/dstar
    let finish := exposureClock (G.data.rate l) (G.p 0 i) Q
    0 < G.p 0 i → 0 < D → D < V → Q < G.p 0 i^2/(2*G.data.rate l) →
      finish+G.pause true < H →
      ((∀ t ∈ Icc finish H, G.reads.attention (physicalReadState i (G.realPath t)) ≤
        G.reads.attentionBar-eps) ∧
      (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i = 0)) ∧
      E.supportRecord ⟨H,hH⟩ true 0 ω = (0,Sum.inl i) ∧
      (∀ t ∈ Icc finish H,
        let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
        let ax := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-error
        let aw := chi0*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error
        ax ≤ G.x t i-G.x 0 i ∧ aw ≤ G.W t i j-G.W 0 i j ∧
        (0 < ax → G.x 0 i < G.x t i) ∧ (0 < aw → G.W 0 i j < G.W t i j) ∧
        ∀ s ∈ Icc finish t,
          (G.x s i-G.x 0 i < ax → G.x s i < G.x t i) ∧
          (G.W s i j-G.W 0 i j < aw → G.W s i j < G.W t i j)) := by
  exact @movingExamination_ending_with_growth Ω _ N n T Λ J _ _ _ E ω i j H xs ws xm wm m1 m2 g1 g2
    ex ew varpi chi0 hH hxs hm1 hm2 hg1 hg2 hex hv h_start h_caps h_dx h_dw h_base h_growth_noise
    h_positive l chi delivery other noise pp xp eps dstar h_identity h_presence_shape h_score h_eps
    h_rate h_rates h_presence h_activity h_delivery h_other h_noise h_initial_qual h_initial_wins

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.23; ORDER L39, installed by L39b. under EW18's separate drive test, falling value can stop
both systematic increases.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The complete EW18 drive, pool and writer margins imply both strictly negative systematic drifts;
their actual net decreases pay twice each common-origin innovation excursion.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `t0`, `t1`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `e`, `Ip`, `Irest`, `Pother`, `Cm`, `Cp`, `Wm`, `xmin`, `xmax`, `mm`, `Tc`, `nx`, `nw`,
`h_domain`, `h_target`, `h_xmin`, `h_branch`, `h_drivegap`, `h_Cm`, `h_gainpos`, `h_write`,
`h_pooltest`, `h_coeff`, `h_noise`.

The complete EW18 coefficient enclosure includes drive, residue and every relation in the activity
input, the full pool, receiving activity, cue presence and relation, actual gain and both writer
terms. `h_pooltest,h_coeff` are the separate numerical drive/writer margin tests. The theorem
derives both strictly negative systematic drifts, ordinary floor flatness on the positive branch,
and finite decreases after twice the common-origin raw excursions. A fall in value alone supplies
none of these signs.

S303 scope: EW18's independent full drive/pool and writer tests imply both negative systematic
drifts and finite decreases after twice the raw innovation allowances. Falling value alone is not
the sign hypothesis.

Source proof: MindFormal.movingExamination_native_cessation. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 23]
theorem result_04_34_clause_23_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {t0 t1 e Ip Irest Pother Cm Cp Wm xmin xmax mm Tc nx nw : ℝ}
    (h_domain : 0 ≤ t0 ∧ t0 ≤ t1)
    (h_target : 0 ≤ Tc) (h_xmin : Tc < xmin) (h_branch : E.mind.activity.g+Tc < 1)
    (h_drivegap : e < Ip) (h_Cm : 0 ≤ Cm) (h_gainpos : 0 < mm)
    (h_write : 0 < (1-E.mind.β)*Cm*(Ip-e)-E.mind.β*xmax*max (Cp-Wm) 0)
    (h_pooltest : E.mind.transform.ψ (e+Irest) ≤
      (E.mind.activity.g+Tc)/(1-(E.mind.activity.g+Tc))*Pother)
    (h_coeff : ∀ t ∈ Icc t0 t1,
      let G := E.supportHistory ω
      (xmin ≤ G.x t i) ∧ (G.x t i ≤ xmax) ∧
      (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) ≤ e) ∧
      (G.data.residue (mindTrace (G.state t) i)+∑ l,G.W t i l*G.x t l ≤ Irest) ∧
      (Pother ≤ otherLoad G.data (G.input t) (G.pulse t) (G.state t) i) ∧
      (Ip ≤ ∑ l,G.W t i l*G.x t l) ∧
      (Cm ≤ G.p t j) ∧ (G.p t j ≤ Cp) ∧ (Wm ≤ G.W t i j) ∧ (mm ≤ G.gain t))
    (h_noise : ∀ t ∈ Icc t0 t1,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ nw) :
    let G := E.supportHistory ω
    let ax := E.mind.activity.ν*(xmin-Tc)
    let aw := mm*((1-E.mind.β)*Cm*(Ip-e)-E.mind.β*xmax*max (Cp-Wm) 0)
    (∀ t ∈ Icc t0 t1,
      (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inl i)) ≤ -ax ∧ -ax < 0) ∧
      (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) ≤ -aw ∧ -aw < 0)) ∧
    ax*(t1-t0)-2*nx ≤ G.x t0 i-G.x t1 i ∧
    aw*(t1-t0)-2*nw ≤ G.W t0 i j-G.W t1 i j := by
  exact @movingExamination_native_cessation Ω _ N n T Λ J _ _ _ E ω i j t0 t1 e Ip Irest Pother Cm
    Cp Wm xmin xmax mm Tc nx nw h_domain h_target h_xmin h_branch h_drivegap h_Cm h_gainpos h_write
    h_pooltest h_coeff h_noise

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 04.34.24; ORDER L39, installed by L39b. EW19's full finite-run certificate protects the stated
finite conclusions jointly with probability at least 1-epsilon_H.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

One measurable own-noise event has the full EW19 error and summed raw/transformed innovation bill,
with every state-dependent loading and all native mode/input mismatches charged on the physical
enclosure.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `H`, `refData`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `hH`, `R`, `stream`, `allowance`, `loading`, `nAllowance`, `nLoading`, `mismatch`, `d0`, `L`,
`delta`, `clearance`, `failure`, `h_allowance`, `h_nAllowance`, `h_stream`, `h_mass`, `h_start`,
`h_d0`, `h_L`, `h_delta`, `h_mismatch`, `h_budget`, `h_drift`, `h_loading`, `h_nLoading`,
`h_clearance`.

`R` is an existing verified full-state reference, not a supplied native conclusion;
`stream,h_mass,h_start` are the preparation conditions. `h_drift,h_loading,h_nLoading` range over
every physical state in the entire declared enclosure, with actual returned inputs and native
pulses. `h_budget` pays the integral of all moving-mode/input drift mismatch. The predictable EW10
multiplier, its Itô identification and the transformed-noise tail bound are derived in
`PresenceInnovation`. One measurable event pays the preparation, every raw coordinate and every
element/horizon transformed innovation, without independence. Exactly zero loading has price zero.
The corridor uses the exact EW19 `2(d0 + varpiStar + delta) exp(2 L H)` constant, with `varpiStar`
the maximum raw/transformed allowance, and removes its own first exit. All pathwise conclusions can
be applied on this same event with their own complete margins.

S303 scope: EW19 derives one measurable event, its full union failure bill, raw and transformed
own-noise bounds, and state error 2(d0+max allowance+delta)exp(2LH). Enclosures use actual native
input/pulse and all physical states in the ball, not all chronological histories.

Source proof: MindFormal.movingExamination_joint_certificate. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "04.34" 24]
theorem result_04_34_clause_24_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (nAllowance nLoading : Fin N × Fin n × T → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance failure : ℝ}
    (h_allowance : ∀ c, 0 < allowance c) (h_nAllowance : ∀ c, 0 < nAllowance c)
    (h_stream : MeasurableSet stream) (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_nLoading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c : Fin N × Fin n × T,
      ∑ j, (Real.exp (-E.mind.η c.2.1*(E.mind.presence (mindTrace s c.1))^2/2)*
        E.mind.amplitude (s,(E.supportHistory ω).input t,(E.supportHistory ω).pulse t)
          (.inr (.inr (.inl c))) j)^2 ≤ nLoading c^2)
    (h_clearance : 2*(d0+max ‖allowance‖ ‖nAllowance‖+delta)*Real.exp (2*L*H) < clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-(failure+
        (∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
          2*Real.exp (-(allowance c^2/(2*loading c^2*H))))) -
        (∑ c, projectedNoisePrice (nAllowance c) (nLoading c) H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (H : ℝ),
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(d0+max ‖allowance‖ ‖nAllowance‖+delta)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
        (∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c) ∧
        ∀ t : ℝ≥0, t ≤ H → ∀ c : Fin N × Fin n × T,
          |valueInnovation (E.mind.η c.2.1) (fun s ↦ (E.supportHistory ω).p s c.1)
            (fun s ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) c.1)
            (fun s ↦ (E.supportHistory ω).driver s.toNNReal (.inr (.inr (.inl c)))) t| < nAllowance c := by
  exact @movingExamination_joint_certificate Ω _ N n T Λ J _ _ _ E H hH refData R stream allowance
    loading nAllowance nLoading mismatch d0 L delta clearance failure h_allowance h_nAllowance
    h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget h_drift h_loading h_nLoading
    h_clearance


end MindFormal
end

namespace MindFormal
noncomputable section
/-- 04.34: EW13's admitted reference family has strictly positive delivered vector (3/4), identity
response, actual attention read x+v, exact curve 5/4+exp(-(3/16)t), strict decrease, and
qualification for every nonnegative time. This is the stated reference-family existence
assertion.
P: none.
E: none.
All implicit type/measure/finiteness instances are P. Inner local
read moduli, reference envelope/margin, template-tail comparison and preparation-law
identification conditions are E; their queried observables, windows, labels and laws are P. No
U. -/
@[clause "04.34" 18]
theorem result_04_34_reference_persistence_identified_L55 :
    ∃ I : EquationInstance 3 1 Unit Unit Unit,
      InstanceAdmission I ∧
      (let C : Fin 3 → ℝ := fun _ ↦ 1/4
       let v0 : Fin 3 → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 2
       let u : Fin 3 → ℝ := fun _ ↦ 1/4
       (∀ r : Fin 3, I.presence (fun _ ↦ 1/4) = C r) ∧
       (∀ t : ℝ, 0 ≤ t → I.reads.attentionBar <
         deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
           (fun _ _ ↦ 1) (1/4) 0 t) ∧
       I.gain (fun _ _ ↦ (3/4 : ℝ)) ≠ I.gain 0 ∧
       (∀ b, I.drift.reward u b = 3/4) ∧
       (∀ z, I.response z = z) ∧
       (∀ s : NativeReadState 1 Unit,
         I.reads.attention s = s.val.1 + s.val.2 0 ()) ∧
       (∀ t : ℝ,
         I.reads.attention ⟨((1/4 : ℝ), fun b a ↦
           deliveredReferenceBank C (fun j ↦ v0 j b a) (I.η b) (I.τ a)
             (I.drift.reward u b) t 0), by norm_num⟩ =
           deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
             (fun _ _ ↦ 1) (1/4) 0 t) ∧
       (∀ b, 0 < I.drift.reward u b) ∧
       (∀ t, deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
         (fun _ _ ↦ 1) (1/4) 0 t = 5/4+Real.exp (-(3/16)*t)) ∧
       StrictAnti (deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
         (fun _ _ ↦ 1) (1/4) 0)) :=
  movingExamination_reference_family_persistence_identified

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory OmissionTests
open scoped NNReal BigOperators

/-- 04.33 TC7's derivative obstruction only; ORDER L63. There are no supplied parameters or
hypotheses. A positive transform-scale interval is constructed. For every scale there and every
later positive rational activity/trace rate, all valid positive cross-feed bounds at the actual
TC7 interior reference state fail the strict TC1 product inequality. Full outgoing-column and
common-pool derivatives and the full II partials are computed. This is entry-only: it does not
construct the later native stop/continue reversal required by clause 3. L63.md records that
unfinished construction; no mathematical stop is claimed.
Named binders: . -/
@[clause "04.33"]
theorem result_04_33_tc7_obstruction_l63 :
    ∃ ε0 > 0, ∀ ε, ∀ he : ε ∈ Ioc (0:ℝ) ε0, ∀ ν lam : ℚ, ∀ hν : 0 < ν, ∀ hlam : 0 < lam,
      ∀ noise : ℝ, ∀ μ1 μ2 γ1 γ2 : ℝ,
      let d := (tc7Instance hν hlam ε he.1 noise).drift
      let q := heldMode (some (0:Fin 6))
      0 < γ1 → 0 < γ2 →
      -μ1 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
        (.inr (.inl 0))) (tc7Levels 0) →
      γ1 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
        (.inr (.inl 0))) (mindRelation tc7Interior 0 2) →
      γ2 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
        (.inl (0,2))) (tc7Levels 0) →
      -μ2 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
        (.inl (0,2))) (mindRelation tc7Interior 0 2) → ¬ μ1*μ2 < γ1*γ2 := by
  exact tc7_no_supercritical_test 

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 04.33 TC7's examination phase only; ORDER L63. P: positive rational activity and trace rates,
positive transform scale, and any completed Brownian ground with one source. All admission, shared
smooth residue interpolation, full moving-writer reference, native focus guards, corridor
clearance and strictly positive required innovation sizes are constructed. On a measurable event
of mass at least 49/51, the original native run keeps the wrong thought's focus and zero external
input, both cue links increase, and the wrong increment exceeds the correct increment. The value
bank remains in the actual drift. E/U: none beyond completed-ground admission. This existential
constant-noise phase does not include the later read and is tagged only to the entry, not clause
3. L63.md gives the exact remaining obligation.
Named binders: `G`, `hG`. -/
@[clause "04.33"]
theorem result_04_33_tc7_examination_l63 (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) :
    let A := tc7Experiment hν hlam ε hε G hG
    let S := A.data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (49/51:ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ t ∈ Icc (0:ℝ) 1,
          ‖(S.globalData z).state t-tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation t‖ ≤
            tc7Tolerance ∧ (S.globalData z).pulse t = heldMode (some 0) ∧
            (S.globalData z).input t = 0) ∧
        (0 < (S.globalData z).W 1 1 2-(S.globalData z).W 0 1 2) ∧
        (S.globalData z).W 1 1 2-(S.globalData z).W 0 1 2 <
          (S.globalData z).W 1 0 2-(S.globalData z).W 0 0 2 := by
  exact tc7_examination_event hν hlam ε hε (G := G) (hG := hG)

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ExaminationEndings ExaminationEndings.EndingCandidate
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 04.34 clause 4; ORDER L75. P: any completed primitive Brownian ground.
E/U: none. Constructs one admitted constant-positive-noise mind and two
StateExperiments with exactly the same mind, ground, start and elapsed horizon 3.
The IV first records at zero and all earlier releases are derived. Their actual
last half-open pulse expiries are 2 and 1: all later pulses vanish and pulses
remain nonzero arbitrarily close from the left. Both complete II terms, two III
rates, D4, reflection, value-sensitive drive and IV/V reads, changing actual
surprise gain and every native act's bounded strict-past return are retained.
The held-presence value comparison pays its full dynamics before transfer.
The common event costs 16 exp(-5000/3)<1; no independence is assumed.
This particular pair additionally has equal exact realized deliveries.
Scope: an existential constant-noise example, not arbitrary state-dependent loadings.
Named binders: `P`, `hP`. -/
@[clause "04.34" 4]
theorem result_04_34_clause_4_L75
    (P : EquationGround Ω Unit) (hP : CompletedEquationGround P) :
    let E₁ := experiment P hP true
    let E₂ := experiment P hP false
    E₁.ground = P ∧ E₂.ground = P ∧ E₁.horizon = 3 ∧ E₂.horizon = 3 ∧
    (0:ℝ)<3 ∧ (2:ℝ)∈Ioo 0 3 ∧ (1:ℝ)∈Ioo 0 3 ∧ (2:ℝ)≠1 ∧
    E₁.mind = E₂.mind ∧ E₁.ground = E₂.ground ∧
      (∀ ω, E₁.start.state ω = E₂.start.state ω) ∧
    ∃ B : Set Ω, MeasurableSet B ∧ 0 < P.μ.real B ∧
      1-16*Real.exp (-(5000/3:ℝ)) ≤ P.μ.real B ∧
      ∀ ω ∈ B,
        E₁.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        E₂.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        LastPulseExpiry (E₁.supportHistory ω) 3 0 2 ∧
        LastPulseExpiry (E₂.supportHistory ω) 3 0 1 ∧
        (∀ b, (∫ t in (0:ℝ)..3,
          (E₁.supportHistory ω).data.reward ((E₁.supportHistory ω).input t) b) =
          ∫ t in (0:ℝ)..3,
          (E₂.supportHistory ω).data.reward ((E₂.supportHistory ω).input t) b) ∧
        ∀ early : Bool,
          (∀ t ∈ Icc (0:ℝ) 3, ∀ b,
            ((experiment P hP early).supportHistory ω).data.reward
              (((experiment P hP early).supportHistory ω).input t) b ∈
                Icc (1/10:ℝ) (1/2+small)) ∧
          ∃ t ∈ Icc (0:ℝ) 3,
            ((experiment P hP early).supportHistory ω).gain t ≠
              ((experiment P hP early).supportHistory ω).gain 0 := by
  refine ⟨rfl,rfl,rfl,rfl,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  exact smooth_pair P hP

/-- 04.34 clause 6; ORDER L75. P: any completed primitive Brownian ground.
E/U: none. The same constructed all-moving pair realizes smooth early/late
redistribution over a positive baseline on every delivered element. Every actual
V act through horizon 3 contributes a bounded causal return; its native calendar
is proved identical in both runs. Hence the displayed elementwise integrals of
ACTUAL received delivery are exactly equal, after action feedback. Actual IV
first records and distinct last pulse expiries 2 and 1, including left-cofinal
activity, hold on the same measurable event of mass at least
1-16 exp(-5000/3)>0. Every full writer, value element/rate, trace, pool,
reflection and required innovation remains in the original constructed histories.
All comparison errors are derived; no record, desired discrepancy or equality
is a premise. This is one admitted constant-positive-noise witness family.
Named binders: `P`, `hP`. -/
@[clause "04.34" 6]
theorem result_04_34_clause_6_L75
    (P : EquationGround Ω Unit) (hP : CompletedEquationGround P) :
    let E₁ := experiment P hP true
    let E₂ := experiment P hP false
    E₁.ground = P ∧ E₂.ground = P ∧ E₁.horizon = 3 ∧ E₂.horizon = 3 ∧
    (0:ℝ)<3 ∧ (2:ℝ)∈Ioo 0 3 ∧ (1:ℝ)∈Ioo 0 3 ∧ (2:ℝ)≠1 ∧
    E₁.mind = E₂.mind ∧ E₁.ground = E₂.ground ∧
      (∀ ω, E₁.start.state ω = E₂.start.state ω) ∧
    ∃ B : Set Ω, MeasurableSet B ∧ 0 < P.μ.real B ∧
      1-16*Real.exp (-(5000/3:ℝ)) ≤ P.μ.real B ∧
      ∀ ω ∈ B,
        E₁.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        E₂.supportRecord 3 true 0 ω = (0,Sum.inl 0) ∧
        LastPulseExpiry (E₁.supportHistory ω) 3 0 2 ∧
        LastPulseExpiry (E₂.supportHistory ω) 3 0 1 ∧
        (∀ b, (∫ t in (0:ℝ)..3,
          (E₁.supportHistory ω).data.reward ((E₁.supportHistory ω).input t) b) =
          ∫ t in (0:ℝ)..3,
          (E₂.supportHistory ω).data.reward ((E₂.supportHistory ω).input t) b) ∧
        ∀ early : Bool,
          (∀ t ∈ Icc (0:ℝ) 3, ∀ b,
            ((experiment P hP early).supportHistory ω).data.reward
              (((experiment P hP early).supportHistory ω).input t) b ∈
                Icc (1/10:ℝ) (1/2+small)) ∧
          ∃ t ∈ Icc (0:ℝ) 3,
            ((experiment P hP early).supportHistory ω).gain t ≠
              ((experiment P hP early).supportHistory ω).gain 0 := by
  refine ⟨rfl,rfl,rfl,rfl,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  exact smooth_pair P hP

end
end MindFormal
