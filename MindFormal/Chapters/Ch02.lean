import MindFormal.Chapters.Ch02.CompanionSuppression
import MindFormal.Chapters.Ch02.ListLearningRun
import MindFormal.Chapters.Ch02.ProbeReportRun
import MindFormal.Chapters.Ch02.Proofs
import MindFormal.Run.ChapterBundles
import MindTag
import MindFormal.Chapters.Ch02.PressAndFanCases
import MindFormal.Chapters.Ch02.ClauseProofs
import MindFormal.Chapters.Ch02.PressTest
import MindFormal.Run.ScoreCorridor
import MindFormal.Run.StateAdapter
import MindFormal.Run.OwnCorridor
import MindFormal.Run.OwnRun
import MindFormal.Chapters.Ch02.DecayingNativeNoise
import MindFormal.Chapters.Ch02.UnconfinedActionRate.Native
import MindFormal.Chapters.Ch02.ReflectedEndpoint.Outcomes
import MindFormal.Chapters.Ch02.Accessibility.Complete
import MindFormal.Example.UnconfinedLearning.ReceivedWriters
import MindFormal.Example.UnconfinedLearning.GaussianIncrements
import MindFormal.Chapters.Ch02.UnconfinedLearning.NativeAttention
import MindFormal.Chapters.Ch02.MatchedSaving.PhysicalReference
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.FullNative
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedMonetary
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 2's statements: every theorem tagged for a chapter 2 entry, with its reading (its docstring)
and its tag. A theorem about noise applies its general form (`…_general`, for any case of noise
meeting the interface) at constant noise, and the `…_state` theorems at the experiment on the mind's
own noise (`StateExperiment`); the general forms are in `Chapters/Ch02/Proofs`.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.1; ORDER 1889. admission-and-adapter: none. own condition: C, T, Λ, n. supplied step:
none. 02.1: counting the four sorts of physical coordinate gives the printed dimension
formula for finite contents, value horizons and trace rates. This is coordinate counting; it
does not claim the physical state alone is Markov.  This is general reference algebra.
Admission/ground/world/start would be unused; the record states the missing admitted-
specific reference identification. -/
@[clause "02.1" 2]
theorem result_02_1_reference (C T Λ : Type*)
    [Fintype C]
    [Fintype T]
    [Fintype Λ]
    (n : ℕ) :
    Fintype.card (CoordinateIndex C n T Λ) =
      Fintype.card C ^ 2 + Fintype.card C * (1 + n * Fintype.card T + Fintype.card Λ) := by
  exact coordinate_count (C := C) (T := T) (Λ := Λ) (n := n)

/-- 02.9; ORDER 1889. admission-and-adapter: none. own condition: C, E, presence, response.
supplied step: none. 02.9: at a fixed horizon III's systematic drift matrix has rank at most
one. This does not constrain the innovation matrix or finite-time changes.  This is general
reference algebra. Admission/ground/world/start would be unused; the record states the
missing admitted-specific reference identification. -/
@[clause "02.9" 2]
theorem result_02_9_reference {C E : Type*}
    [Finite C]
    [Fintype E]
    (presence : C → ℝ)
    (response : E → ℝ) :
    (valueDrift presence response).rank ≤ 1 := by
  exact valueDrift_rank_le_one (C := C) (E := E) (presence := presence) (response := response)

/-- 02.15; ORDER 1890, S123 F4. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment. own condition: N, n, l, γ,
amplitude, duration, gap. supplied step: none. For the admitted experiment's positive
trace rate and arbitrary real multiplier, amplitude, duration and gap, the displayed
exponential integral equals the displayed overlap formula. Its physical reading as
successive rectangular pulses requires the appropriate duration and ordering; actual
filtering, writing and recall consequences remain separate. -/
@[clause "02.15" 2]
theorem result_02_15_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (l : Λ)
    (γ amplitude duration gap : ℝ) :
    (∫ s in (0 : ℝ)..duration,
      γ * amplitude ^ 2 * (1 - Real.exp (-(experiment.data.data.rate l) * duration)) *
        Real.exp (-(experiment.data.data.rate l) * (gap + s))) =
    γ * amplitude ^ 2 / (experiment.data.data.rate l) * (1 - Real.exp (-(experiment.data.data.rate
      l) * duration)) ^ 2 *
      Real.exp (-(experiment.data.data.rate l) * gap) :=
  result_02_15_reference_general experiment.toNoise l γ amplitude duration gap

/-- 02.16; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: b, Q, companion, feedback, weight, hc, hf, hw. supplied step:
none. 02.16 (16.2)-(16.3): a positive companion presence reduces every positive shock
contribution when the accumulated feedback is positive. The exact integrand difference is
retained, not replaced by a conclusion about pressing; separable-presence approximation and
finite shock sums still need their bounds. -/
@[clause "02.16"]
theorem result_02_16_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (b : Fin n)
    (Q : ℝ)
    {companion feedback weight : ℝ}
    (hc : 0 < companion)
    (hf : 0 < feedback)
    (hw : 0 < weight) :
    weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) -
      weight * Real.exp (-(experiment.data.data.η b) * (Q + companion ^ 2) * feedback) =
      weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) *
        (1 - Real.exp (-(experiment.data.data.η b) * companion ^ 2 * feedback)) ∧
    weight * Real.exp (-(experiment.data.data.η b) * (Q + companion ^ 2) * feedback) <
      weight * Real.exp (-(experiment.data.data.η b) * Q * feedback) :=
  result_02_16_reference_general experiment.toNoise b Q hc hf hw

/-- 02.17; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: firstReady, secondReady, onset. supplied step: none. 02.17
(17.1): subtracting the second onset from the earliest time that both readiness and the
native pause permit gives the printed max formula. Persistent readiness, first-response
order and rival exclusion must separately justify using these two times for the actual
second response. -/
@[clause "02.17" 3]
theorem result_02_17_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (firstReady secondReady onset : ℝ) :
    max (firstReady + (experiment.data.pause false)) (onset + secondReady) - onset =
      max secondReady (firstReady + (experiment.data.pause false) - onset) :=
  result_02_17_reference_general experiment.toNoise firstReady secondReady onset

/-- 02.18; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: target, prepared, need, hp, hs, hn. supplied step: none. 02.18
(18.2): a strictly positive subthreshold preparation shortens the correct reference response
time by the printed logarithmic amount. The rival, pretarget peak and native release margins
are required separately for a task. -/
@[clause "02.18" 1]
theorem result_02_18_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {target prepared need : ℝ}
    (hp : 0 < prepared)
    (hs : prepared < need)
    (hn : need < target) :
    passageTime (experiment.data.data.activity.ν) target 0 need - passageTime
      (experiment.data.data.activity.ν) target prepared need =
      Real.log (target / (target - prepared)) / (experiment.data.data.activity.ν) ∧
    0 < passageTime (experiment.data.data.activity.ν) target 0 need - passageTime
      (experiment.data.data.activity.ν) target prepared need :=
  result_02_18_reference_general experiment.toNoise hp hs hn

/-- 02.19; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: small, large, start, need, hs, hn, ht. supplied step: none. 02.19
F4, 03.15 S2, 04.21: with a shared start and requirement, increasing a reachable constant
target strictly shortens its reference crossing time. Native release can mask this
difference and unbounded noisy means need tails. -/
@[clause "02.19"]
theorem result_02_19_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {small large start need : ℝ}
    (hs : start < need)
    (hn : need < small)
    (ht : small < large) :
    passageTime (experiment.data.data.activity.ν) large start need < passageTime
      (experiment.data.data.activity.ν) small start need :=
  result_02_19_reference_general experiment.toNoise hs hn ht

/-- 02.20; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: target, start. supplied step: none. 03.19, 05.26: the exponential
solves I's held-target reference equation at every real time. It is not asserted to be the
noisy mind's mean. -/
@[clause "02.20" 1]
theorem result_02_20_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (target start : ℝ) :
    ReferenceEquation (experiment.data.data.activity.ν) target (referenceActivity
      (experiment.data.data.activity.ν) target start) :=
  result_02_20_reference_general experiment.toNoise target start

/-- 02.15; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
CF, CB. own condition: kF, kB, forward, backward, hne, EF, EB, hEF, hEB, aF, aB, ε, LF, UF,
LB, UB, hF, hB, hbadF, hbadB, opportunityMargin. supplied step: recallScoreCalibrationF,
recallScoreCalibrationB. 02.15 (15.3) and the reported opportunity-adjusted order: two
actual opportunity populations CF,CB, eligible fractions aF,aB, joint failure rates aF
epsilon,aB epsilon and source strict margin (aF+aB)(1-epsilon)>1 give CRP(+1)>CRP(-1). The
named recallScoreCalibration hypotheses supply the unproved learning/recall-score
identification in each population, including the actual native pause bounds; no Tube or
observed winner is a premise. -/
@[clause "02.15" if recallScoreCalibrationF recallScoreCalibrationB]
theorem result_02_15_live (CF CB : AdmittedFrozen Ω N n T Λ J)
    (kF kB : ℕ)
    (forward backward : Fin N)
    (hne : forward ≠ backward)
    (EF EB : Set Ω)
    (hEF : MeasurableSet EF)
    (hEB : MeasurableSet EB)
    {aF aB ε LF UF LB UB : ℝ}
    (hF : CF.run.data.μ.real EF = aF)
    (hB : CB.run.data.μ.real EB = aB)
    (hbadF : CF.run.data.μ.real (EF ∩ CF.run.goodᶜ) ≤ aF*ε)
    (hbadB : CB.run.data.μ.real (EB ∩ CB.run.goodᶜ) ≤ aB*ε)
    (opportunityMargin : 1 < (aF+aB)*(1-ε))
    (recallScoreCalibrationF : ∀ z ∈ EF, LiveWindowCalibration CF.run kF forward LF UF)
    (recallScoreCalibrationB : ∀ z ∈ EB, LiveWindowCalibration CB.run kB forward LB UB) :
    CB.run.data.μ.real (CB.run.label kB backward) < CF.run.data.μ.real (CF.run.label kF forward) :=
  result_02_15_live_general CF.toNoise CB.toNoise kF kB forward backward hne EF EB hEF hEB hF hB
    hbadF hbadB opportunityMargin recallScoreCalibrationF recallScoreCalibrationB

/-- 02.16; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C, B. own condition: i, definedTrials, hdefined, hd, hpos, npress, baseline, hb, hi.
supplied step: nativePressFloorIdentification. 02.16 (16.5): for constructed test/baseline
runs, the conditional mean press ratio differs from n/(n+B0) by at most p. definedTrials is
exactly the positive actual total count, measurable and of positive mass; the ratio is
integrable for its normalized measure. nativePressFloorIdentification names the still-
unproved step from (16.4), the x-a_v v press-score bounds, endpoint/count-boundary clearance
and persistent eligibility after release to the two actual counts n,B0 on the common
corridor. It is supplied, not proved; it is a count identity, not a mean or probability-
order assumption. -/
@[clause "02.16" 3 if nativePressFloorIdentification]
theorem result_02_16_live (C B : AdmittedFrozen Ω N n T Λ J)
    (i : Fin N)
    (definedTrials : Set Ω)
    (hdefined : definedTrials = {z | 0 < C.run.count i z+B.run.count i z})
    (hd : MeasurableSet definedTrials)
    (hpos : 0 < C.run.data.μ.real definedTrials)
    (npress baseline : ℕ)
    (hb : 0 < baseline)
    (hi : Integrable (C.run.pressRatio B.run i) (cond C.run.data.μ definedTrials))
    (nativePressFloorIdentification : ∀ z ∈ C.run.good,
      C.run.count i z = npress ∧ B.run.count i z = baseline) :
    let r := (npress : ℝ)/((npress : ℝ)+(baseline : ℝ))
    r-C.run.control.failure ≤ ∫ z, C.run.pressRatio B.run i z ∂(cond C.run.data.μ definedTrials) ∧
    (∫ z, C.run.pressRatio B.run i z ∂(cond C.run.data.μ definedTrials)) ≤ r+C.run.control.failure
        :=
  result_02_16_live_general C.toNoise B.toNoise i definedTrials hdefined hd hpos npress baseline hb
    hi nativePressFloorIdentification

/-- 02.16; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
compound, single. own condition: sourceRatioMargin. supplied step:
compound.nativePressFloorIdentification, single.nativePressFloorIdentification. 02.16 (16.5)
mean order: the source strict ratio gap exceeds epsilonC/(1-epsilonC)+epsilonS/(1-epsilonS).
For the constructed test and baseline runs, positive defined-trial groups, integrable
bounded ratios and the explicitly supplied nativePressFloorIdentification of each case, the
compound conditional mean ratio is larger. No no-press trial is zero-filled into either
conditional mean. The floor identification remains unproved. -/
@[clause "02.16" 3 if compound.nativePressFloorIdentification single.nativePressFloorIdentification]
theorem result_02_16_live_order (compound single : AdmittedPressCase (Ω := Ω) (N := N) (n := n) (T
  := T) (Λ := Λ) (J := J))
    (sourceRatioMargin : single.run.C.control.failure/(1-single.run.C.control.failure)+
      compound.run.C.control.failure/(1-compound.run.C.control.failure) <
        compound.run.ratio-single.run.ratio) :
    single.run.mean < compound.run.mean :=
  result_02_16_live_order_general compound.toNoise single.toNoise sourceRatioMargin

/-- 02.17; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: i, j, s, r₁minus, r₁plus, r₂minus, r₂plus, first, hfirst. supplied step:
postTargetScoreCalibration, hphase. 02.17 (17.1): actual R2 latency, measured from onset s,
is in [max(r2minus,r1minus+theta-s), max(r2plus,r1plus+theta-s)] with probability at least
1-failure. postTargetScoreCalibration explicitly supplies the unproved translation of the
source's post-completion target swap, persistent R2 and rival margins to reference windows.
Its second window starts at its own phase and uses the constructed first event plus theta,
not a forced act. -/
@[clause "02.17" if postTargetScoreCalibration hphase]
theorem result_02_17_live (C : AdmittedFrozen Ω N n T Λ J)
    (i j : Fin N)
    (s r₁minus r₁plus r₂minus r₂plus : ℝ)
    (first : LiveWindowMargins C.run i r₁minus r₁plus)
    (hfirst : first.phase = 0)
    (postTargetScoreCalibration : LiveWindowMargins C.run j (s+r₂minus)
      (max (s+r₂plus) (r₁plus+C.run.data.pause false)))
    (hphase : postTargetScoreCalibration.phase ≤ r₁minus+C.run.data.pause false) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (C.run.record 1 z).2 = Sum.inl j ∧
      (C.run.record 1 z).1-s ∈ Icc (max r₂minus (r₁minus+C.run.data.pause false-s))
        (max r₂plus (r₁plus+C.run.data.pause false-s))} :=
  result_02_17_live_general C.toNoise i j s r₁minus r₁plus r₂minus r₂plus first hfirst
    postTargetScoreCalibration hphase

/-- 02.18; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: k, correct, sensory, L, U, sensoryMargin. supplied step:
orientationScoreCalibration. 02.18 (18.6): simultaneous correct native orientation action
and no sensory awareness have probability >=1-failure. The sensory reference stays below its
actual awareness bar by the computed state error; the action margin is the source's
deadline/persistent winner/rival score window on the same corridor.
orientationScoreCalibration supplies, and does not prove, the learned raw load/full-pool
bounds' identification with that reference window. -/
@[clause "02.18" 4 if orientationScoreCalibration]
theorem result_02_18_live (C : AdmittedFrozen Ω N n T Λ J)
    (k : ℕ)
    (correct sensory : Fin N)
    {L U : ℝ}
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory))+
        C.run.control.error < C.run.data.reads.awarenessBar)
    (orientationScoreCalibration : LiveWindowCalibration C.run k correct L U) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act k correct L U ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl sensory)) <
          C.run.data.reads.awarenessBar} :=
  result_02_18_live_general C.toNoise k correct sensory sensoryMargin orientationScoreCalibration

/-- 02.19; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: k, i, F. supplied step: F.fanScoreCalibration, F.actual_release_lower.
02.19 F8: under the source F7 headroom and inverse-read calibration in F, the actual correct
native action lies in [L_n,U_n] with probability >=1-failure. The full run, corridor and
native schedule are constructed. The named fanScoreCalibration remains supplied; this is
finite-horizon correctness and latency, with no assertion about unrestricted means. -/
@[clause "02.19" if F.fanScoreCalibration F.actual_release_lower]
theorem result_02_19_live_finite (C : AdmittedFrozen Ω N n T Λ J)
    (k : ℕ)
    (i : Fin N)
    (F : LiveFanWindow C.run k i) :
    C.run.good ⊆ C.run.act k i F.lower F.upper ∧
      1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act k i F.lower F.upper) :=
  result_02_19_live_finite_general C.toNoise k i F

/-- 02.19; ORDER 1890, S123 F5. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, k, i, F,
correctTrials, hc, hp, scoredCorrectWindow, tailL2, M, hM, conditionalSecondMoment.
supplied step: F.fanScoreCalibration, F.actual_release_lower. With the supplied fan score
and lower-release identifications, condition on a measurable group of positive mass
containing the certified correct-action window, and assume square-integrable scored
latency with second moment at most M², M≥0. Its conditional mean lies between L(1−ε) and
U+M√ε, where L,U are the fan endpoints; permanent absence scores zero and completion is
not proved. The old unused markers _completion remain omitted; their properties are not
inferred. -/
@[clause "02.19" if F.fanScoreCalibration F.actual_release_lower]
theorem result_02_19_live_mean (C : AdmittedFrozen Ω N n T Λ J)
    (k : ℕ)
    (i : Fin N)
    (F : LiveFanWindow C.run k i)
    (correctTrials : Set Ω)
    (hc : MeasurableSet correctTrials)
    (hp : 0 < C.run.data.μ.real correctTrials)
    (scoredCorrectWindow : C.run.act k i F.lower F.upper ⊆ correctTrials)
    (tailL2 : MemLp (C.run.latency k) 2 (cond C.run.data.μ correctTrials))
    {M : ℝ}
    (hM : 0 ≤ M)
    (conditionalSecondMoment : (∫ z, C.run.latency k z^2 ∂(cond C.run.data.μ correctTrials)) ≤
      M^2) :
    F.lower*(1-C.run.control.failure) ≤ ∫ z, C.run.latency k z ∂(cond C.run.data.μ correctTrials)
      ∧
      (∫ z, C.run.latency k z ∂(cond C.run.data.μ correctTrials)) ≤
        F.upper+M*Real.sqrt C.run.control.failure :=
  result_02_19_live_mean_general C.toNoise k i F correctTrials hc hp scoredCorrectWindow tailL2 hM
    conditionalSecondMoment

/-- 02.19; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
CH, CL. own condition: kH, kL, iH, iL, FH, FL. supplied step: FH.fanScoreCalibration,
FH.actual_release_lower, FL.fanScoreCalibration, FL.actual_release_lower. Retained result,
with the scope corrections below: 02.19 finite comparison: supplied fan reference windows FH
and FL, including their fanScoreCalibration fields, give the displayed non-strict real
latency-difference bound on the product of the two admitted experiments, with failure at
most the sum of the two controls. The displayed difference need not be positive; there is no
moment or completion conclusion. Omitted _sourceGap: positivity of the displayed separation;
the non-strict lower-bound theorem also holds when that separation is nonpositive. -/
@[clause "02.19" if FH.fanScoreCalibration FH.actual_release_lower FL.fanScoreCalibration
  FL.actual_release_lower]
theorem result_02_19_live_finite_order (CH CL : AdmittedFrozen Ω N n T Λ J)
    (kH kL : ℕ)
    (iH iL : Fin N)
    (FH : LiveFanWindow CH.run kH iH)
    (FL : LiveFanWindow CL.run kL iL) :
    1-(CH.run.control.failure+CL.run.control.failure) ≤
      (CH.run.data.μ.prod CL.run.data.μ).real {z | FH.lower-FL.upper ≤
        CH.run.latency kH z.1-CL.run.latency kL z.2} :=
  result_02_19_live_finite_order_general CH.toNoise CL.toNoise kH kL iH iL FH FL

/-- 02.1: admission-and-adapter: E (mind, admission, constant amplitudes, Brownian probability
ground, completion, constructed world, physical start). Own conditions: realization z, time
t and content i. Supplied steps: none. At the actual constructed state, with its actual
input and pulse, every complete-pool target is in [0,1-g). This is an instantaneous target
bound, not a bound on noisy activity; no numerical instance is inferred. -/
@[clause "02.1" 6]
theorem result_02_1_live (E : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (t : ℝ) (i : Fin N) :
    let G := E.data.toPhysicalBrownianData.globalData z
    let d := E.data.toPhysicalBrownianData.data
    0 ≤ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (G.input t) (G.pulse t) (G.state t)) i ∧
    normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (G.input t) (G.pulse t) (G.state t)) i < 1-d.activity.g :=
  result_02_1_live_general E.toNoise z t i

/-- 02.9: admission-and-adapter: E with every field of AdmittedExperiment. Own conditions:
realization z, time t and value horizon a. Supplied steps: none. The instantaneous
systematic III drift evaluated on the constructed noisy run has rank at most one across
contents and value elements. The actual input, all contributors to surprise and the admitted
response remain in this matrix. This places no rank bound on innovations or finite changes. -/
@[clause "02.9" 2]
theorem result_02_9_live (E : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (t : ℝ) (a : T) :
    let G := E.data.toPhysicalBrownianData.globalData z
    let d := E.data.toPhysicalBrownianData.data
    Matrix.rank (fun (i : Fin N) (b : Fin n) ↦
      assembledDrift d (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (i,b,a))))) ≤ 1 :=
  result_02_9_live_general E.toNoise z t a

/-- 02.12: admission-and-adapter: E carries precisely the seven named foundation objects,
including constant amplitudes and completed supplied Brownian ground. Own conditions: none.
Supplied steps: none beyond those adapter inputs. The constructed run satisfies all seven
CompleteRun fields; this is the existing constant-noise ordinary-floor scope, with empty
entering records. The source's wider noise, extra boundaries and mean estimate remain
unproved. This existence result has no separate numerical reference formula. -/
@[clause "02.12" 1]
theorem result_02_12_live (E : AdmittedExperiment Ω N n T Λ J) :
    E.data.toPhysicalBrownianData.EvaluatedCompleteRun :=
  result_02_12_live_general E.toNoise

/-- 02.20: admission-and-adapter: C.experiment with all seven foundation inputs. Own conditions:
C.horizon, verified C.reference and C.control. Supplied steps: none. Admission supplies both
score regularities. The full state and both scores have the constructed common-event frozen-
reference Tubes and computed failure/error allowances; neither Tube nor solved run is
assumed. Sharp activity-only estimates and mean identities stay open. -/
@[clause "02.20" 2]
theorem result_02_20_live (C : AdmittedFrozen Ω N n T Λ J) :
    Nonempty (FrozenTubeFamily C.experiment.data.toPhysicalBrownianData
      C.reference C.control
      ⟨C.experiment.admission.attention_lipschitz,
        C.experiment.admission.output_lipschitz⟩) :=
  result_02_20_live_general C.toNoise

/-- 02.9 clause 3; ORDER L01. Admission-and-adapter: experiment contains the
instance, admission, constant amplitudes, completed independent Brownian ground,
constructed strict-past world and physical start. Own conditions: z, t, i, h,
b, a are a realization, time, two contents, value element and horizon. No supplied
step. On the constructed state, III's complete systematic drift satisfies the
cross-multiplied proportionality identity, including zero presences. The
innovations and time-integrated value changes are separate. This restates
valueDrift_proportional with the actual full surprise and traced presences. -/
@[clause "02.9" 3]
theorem result_02_9_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (t : ℝ) (i h : Fin N) (b : Fin n) (a : T) :
    let G := experiment.data.toPhysicalBrownianData.globalData z
    G.p t h * mindValue (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)) i b a -
      G.p t i *
        mindValue (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)) h b a = 0 :=
  result_02_9_clause_3_general experiment.toNoise z t i h b a

/-- 02.12 clause 3; ORDER L01. Admission-and-adapter: experiment contains the
instance, admission, constant amplitudes, completed independent Brownian ground,
constructed strict-past world and physical start. Own conditions: z, H and c
are any realization, nonnegative horizon and selector (true focus, false action).
No supplied step. Both constructed native records have finite counts bounded by
one plus the floor of horizon over their own positive pause. This is a pathwise
count cap, including the common null-set completion, restating
physicalGlobal_event_count; it uses no independence or reflection estimate. -/
@[clause "02.12" 3]
theorem result_02_12_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (H : ℝ≥0) (c : Bool) :
    Set.Finite {j | censorNativeEvent H
      ((experiment.data.toPhysicalBrownianData.globalData z).event c j) ≠ none} ∧
    Set.ncard {j | censorNativeEvent H
      ((experiment.data.toPhysicalBrownianData.globalData z).event c j) ≠ none} ≤
      1 + ⌊(H : ℝ) / experiment.data.pause c⌋₊ :=
  result_02_12_clause_3_general experiment.toNoise z H c

/-- 02.12 (clause 2 in part: one global run on the mind's own noise, on every draw); ORDER O25
(O23 at one truncation). Admission-and-adapter: experiment on the mind's own noise (StateExperiment:
an admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world, square-integrable start, a horizon H, a truncation radius R and input clamp U, and each
row's loading bound over the truncation). Own conditions: none; the truncation is only the first of
the levels `k` (radius R + k, clamp U + k). The exit of a truncation is the first time its state
reaches the radius, or the last time up to which its world input stays within the clamp at almost
every time, whichever is first (`StateMindData.ownExit`; not a stopping time, `[0, exit]`
predictable). Supplied step: none. Conclusion: (i) the run on its own noise on every draw: almost
surely some level's exit is at or beyond H, and the run of the experiment driven by the mind's own
driver (`StateExperiment.own`, the limit of the levels' drivers) is that level's run, which
through H is the mind's run on its own noise (`OnOwnNoise`: the bridge's state, physical, its noise
the instance's amplitude at its own state, input and focus); (ii) uniqueness up to the smaller
exit: for any radius r ≥ R and clamp U' ≥ U, with any allowances, almost surely the state truncated
there agrees with the experiment's at every time up to the experiment's exit; (iii) the exits are
nondecreasing in the level, almost surely; (iv) the chance that level k's exit falls before H tends
to zero as k grows. Not stated: declared additional floors and caps (the run reflects at the
activity floor only; the interval product reflection is not in the run). -/
@[clause "02.12"]
theorem result_02_12_state (experiment : StateExperiment Ω N n T Λ J) :
    (∀ᵐ ω ∂experiment.ground.μ, ∃ k : ℕ,
      (experiment.horizon : WithTop ℝ≥0) ≤ (experiment.bridge.level k).ownExit ω ∧
        experiment.own.data.toPhysicalNoiseData.globalData ω =
          (experiment.level k).toNoise.data.toPhysicalNoiseData.globalData ω ∧
        (experiment.level k).OnOwnNoise ω experiment.horizon) ∧
    (∀ (r U : ℝ≥0) (hr : 0 < r) (A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ)
      (hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i),
      experiment.radius ≤ r → experiment.inputBound ≤ U →
        ∀ᵐ ω ∂experiment.ground.μ, ∀ t : ℝ≥0,
          (t : WithTop ℝ≥0) ≤ experiment.bridge.ownExit ω →
          (experiment.bridge.retrunc r hr U A hA).finalStage.state t ω =
            experiment.bridge.finalStage.state t ω) ∧
    (∀ k k' : ℕ, k ≤ k' → ∀ᵐ ω ∂experiment.ground.μ,
      (experiment.bridge.level k).ownExit ω ≤ (experiment.bridge.level k').ownExit ω) ∧
    Filter.Tendsto (fun k : ℕ ↦ experiment.ground.μ
      {ω | (experiment.bridge.level k).ownExit ω < experiment.horizon}) Filter.atTop (𝓝 0) := by
  refine ⟨experiment.own_run, fun r U hr A hA hRr hUU ↦ ?_, fun k k' hkk ↦ ?_,
    experiment.level_exit_tendsto⟩
  · filter_upwards [StateMindData.state_retrunc_exit (M := experiment.bridge) (hr := hr) (A := A)
      (hA := hA) hRr hUU] with ω h using h.2
  · filter_upwards [experiment.bridge.level_agree hkk] with ω h using h.2.2.1

/-- 02.12 (clause 2 in part: the run on the mind's own noise, its exit closed on an event, and one
run for every truncation radius); ORDER O24. Admission-and-adapter: experiment on the mind's own
noise (StateExperiment, as in result_02_12_state). Own conditions: a set B of states strictly
inside the ball of the truncation radius R and a set V of inputs within the clamp U; a radius
R' ≥ R with its allowances and each row's loading bound over its truncation. Supplied step: none.
Conclusion: almost surely, (i) up to every time within the horizon up to which the run stays in B
and its world input in V, the run is the mind's run on its own noise (`OnOwnNoise`: the bridge's
state, physical, its noise the instance's amplitude at its own state, input and focus), the state
staying in the ball and its input in the clamp; (ii) the state truncated at R' agrees with the state
truncated at R up to the first time the latter reaches R, a stopping time; and up to any time before
which the state truncated at R stays strictly inside its ball and both runs are on their own noise,
the two runs agree. Not stated: the truncations for two clamps agreeing (the world's input is only
progressive, so its exit from a clamp is not a stopping time), the clamp's exit as the clamp grows,
and declared floors and caps. -/
@[clause "02.12"]
theorem result_02_12_own (experiment : StateExperiment Ω N n T Λ J)
    {B : Set (MindState (Fin N) n T Λ)} {V : Set (Fin N → ℝ)}
    (hB : ∀ x ∈ B, ‖x‖ < experiment.radius) (hV : ∀ u ∈ V, ‖u‖ ≤ experiment.inputBound)
    {r : ℝ≥0} (hr : 0 < r) (hRr : experiment.radius ≤ r)
    (allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i)
    (bound : CoordinateIndex (Fin N) n T Λ → ℝ) (bound_pos : ∀ c, 0 < bound c)
    (amp_bound : ∀ c, ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ r → ‖z.2.1‖ ≤ experiment.inputBound →
      ∑ k, (experiment.mind.amplitude z c k) ^ 2 ≤ bound c ^ 2) :
    (∀ᵐ ω ∂experiment.ground.μ, ∀ t ≤ experiment.horizon,
      (∀ s ≤ t, ((experiment.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val ∈ B ∧
        (experiment.toNoise.data.toPhysicalNoiseData.globalData ω).input s ∈ V) →
      experiment.OnOwnNoise ω t ∧ ∀ s ≤ t, ‖experiment.bridge.finalStage.state s ω‖ ≤
        experiment.radius ∧ ‖strictPastInput experiment.world.world s
          (experiment.bridge.finalStage.records ω false) ω‖ ≤ experiment.inputBound) ∧
    ∀ᵐ ω ∂experiment.ground.μ,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
          exitTime experiment.bridge.finalStage.state experiment.radius ω →
        (experiment.withRadius r hr allow allow_pos bound bound_pos
          amp_bound).bridge.finalStage.state t ω = experiment.bridge.finalStage.state t ω) ∧
      ∀ t : ℝ≥0, (∀ s ≤ t, ‖experiment.bridge.finalStage.state s ω‖ < experiment.radius) →
        experiment.OnOwnNoise ω t →
        (experiment.withRadius r hr allow allow_pos bound bound_pos amp_bound).OnOwnNoise ω t →
        ∀ s ≤ t, ((PhysicalNoiseData.globalData (experiment.withRadius r hr allow allow_pos bound
          bound_pos amp_bound).toNoise.data.toPhysicalNoiseData ω).path s).val =
            ((experiment.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val :=
  ⟨experiment.onOwnNoise_of_run hB hV, experiment.run_withRadius hRr⟩

/-- 02.1 clause 4; ORDER O04. Admission-and-adapter: E, the admitted experiment at constant noise
(instance, admission, constant amplitudes, completed Brownian ground, constructed strict-past
world, measurable physical start). Own conditions: a realization z and a nonnegative time t.
Supplied step: none. Conclusion: on the constructed run the world's input to every content
outside the sensed set C_in is zero and every input is nonnegative; the primary set B lies
inside C_in; and the value delivery that III reads, kappa(u_B), takes only the primary
channels, for every input array. No bound on the size of input is asserted. -/
@[clause "02.1" 4]
theorem result_02_1_clause_4 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) (t : ℝ≥0) :
    let G := E.data.toPhysicalBrownianData.globalData z
    (∀ i, i ∉ E.mind.sensed → G.input t i = 0) ∧ (∀ i, 0 ≤ G.input t i) ∧
    E.mind.primary ⊆ E.mind.sensed ∧
    ∀ u : Fin N → ℝ, G.data.reward u = E.mind.delivery (fun i ↦ u i.val) :=
  result_02_1_clause_4_general E.toNoise z t

/-- 02.1 clause 5; ORDER O04. Admission-and-adapter: E. Own conditions: a realization z, a time
t>=0 and a content i. Supplied step: none. Conclusion: the constructed run's activity of i is
its start plus the integral of nu{[psi(I_i)/P-g]_+ - x_i}, plus its own innovation and floor
push, where at each time I_j=D(u_j,q_j,v_j)+R(r_j)+sum_l W_jl x_l is evaluated on the actual
state, input and attention pulse, and P=sigma+sum_j psi(I_j) sums every content. The displayed
field is the run's own activity drift; no content is left out of the pool. -/
@[clause "02.1" 5]
theorem result_02_1_clause_5 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) (t : ℝ)
    (ht : 0 ≤ t) (i : Fin N) :
    let G := E.data.toPhysicalBrownianData.globalData z
    let I : ℝ → Fin N → ℝ := fun s j ↦ G.data.drive (G.input s j) (G.pulse s j)
      (mindValue (G.state s) j) + G.data.residue (mindTrace (G.state s) j) +
        ∑ l, mindRelation (G.state s) j l * mindActivity (G.state s) l
    mindActivity (G.state t) i = mindActivity (G.state 0) i +
      (∫ s in (0 : ℝ)..t, G.data.activity.ν *
        (max (G.data.transform.ψ (I s i) /
          (G.data.activity.σ + ∑ j, G.data.transform.ψ (I s j)) - G.data.activity.g) 0 -
          mindActivity (G.state s) i)) +
      G.driver t.toNNReal (.inr (.inl i)) + G.realPush t i :=
  result_02_1_clause_5_general E.toNoise z t ht i

/-- 02.9 clause 1; ORDER O04. Admission-and-adapter: E. Own conditions: a realization z and a time
t>=0. Supplied step: none. Conclusion: on the constructed run each presence p_j=c(r_j) has
right derivative chi_j, the presence rate sum_l dc_l(r_j) lambda_l (x_j-r_j(lambda_l)), on
t>=0; and III's systematic value change of content i at element b and horizon a is p_i eta_b
k(delta)_b, with delta(a)_c=kappa(u_B)_c+sum_j chi_j v_jc(a)-Pi_c(a)/tau_a and Pi_c(a)=sum_j
p_j v_jc(a): one surprise per horizon, allotted by each content's traced presence. -/
@[clause "02.9" 1]
theorem result_02_9_clause_1 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) (t : ℝ)
    (ht : 0 ≤ t) :
    let G := E.data.toPhysicalBrownianData.globalData z
    let p : Fin N → ℝ := fun j ↦ G.data.presence (mindTrace (G.state t) j)
    let χ : Fin N → ℝ := fun j ↦ assembledPresenceRate G.data (G.state t) j
    (∀ j, HasDerivWithinAt (fun s ↦ G.data.presence (mindTrace (G.state s) j)) (χ j)
      (Ici 0) t) ∧
    ∀ i b a, assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, b, a)))) =
      p i * (G.data.η b * G.data.response (fun c ↦ G.data.reward (G.input t) c +
        ∑ j, χ j * mindValue (G.state t) j c a -
          (∑ j, p j * mindValue (G.state t) j c a) / G.data.τ a) b) :=
  result_02_9_clause_1_general E.toNoise z t ht

/-- 02.9 clause 4; ORDER O04. Admission-and-adapter: E (its coefficients). Own conditions: any
state s, input u, attention q, contents i, j, elements a, b and horizon tau, and the Claim's
differentiability point: response component a differentiable in element b at the evaluated
surprise delta(tau), with partial derivative Dk (hk). Supplied step: none. Conclusion: varying
only v_jb(tau), with activity, traces, input and attention held, III's drift of v_ia(tau) has
derivative p_i eta_a Dk (chi_j-p_j/tau); it is nonzero exactly when p_i, Dk and chi_j-p_j/tau
are nonzero. It is a partial derivative of the drift field, not a time derivative. -/
@[clause "02.9" 4]
theorem result_02_9_clause_4 (E : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) (a b : Fin n) (τ : T)
    {Dk : ℝ}
    (hk : HasDerivAt (fun r ↦ E.data.toPhysicalBrownianData.data.response (Function.update
      (assembledResidual E.data.toPhysicalBrownianData.data u s τ) b r) a) Dk
      (assembledResidual E.data.toPhysicalBrownianData.data u s τ b)) :
    let d := E.data.toPhysicalBrownianData.data
    let D := d.presence (mindTrace s i) * d.η a * Dk *
      (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ τ)
    HasDerivAt (fun r ↦ assembledDrift d u q (Function.update s (.inr (.inr (.inl (j, b, τ)))) r)
        (.inr (.inr (.inl (i, a, τ))))) D (mindValue s j b τ) ∧
      (D ≠ 0 ↔ d.presence (mindTrace s i) ≠ 0 ∧ Dk ≠ 0 ∧
        assembledPresenceRate d s j ≠ d.presence (mindTrace s j) / d.τ τ) :=
  result_02_9_clause_4_general E.toNoise u q s i j a b τ hk

/-- 02.9 clause 5; ORDER O04. Admission-and-adapter: E. Own conditions: a realization z, a time t
and a horizon tau. Supplied step: none. Conclusion, on the constructed run: (i) zero surprise
delta(tau)=0 makes every systematic value change at tau zero, by k(0)=0 from admission; (ii)
each change is c(r_i) eta_b k(delta)_b, with no activity factor, and is nonzero exactly when
the presence c(r_i) and k(delta)_b are nonzero; (iii) if a content's activity is zero on
[t0,t1], each of its traces is r(t0)exp(-lambda(t1-t0)), so presence keeps reading a lingering
trace. Innovations are not part of this drift. -/
@[clause "02.9" 5]
theorem result_02_9_clause_5 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) (t : ℝ)
    (τ : T) :
    let G := E.data.toPhysicalBrownianData.globalData z
    let d := G.data
    let δ := assembledResidual d (G.input t) (G.state t) τ
    ((δ = 0 → ∀ i b, assembledDrift d (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i, b, τ)))) = 0) ∧
    ∀ i b, assembledDrift d (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i, b, τ)))) =
        d.presence (mindTrace (G.state t) i) * d.η b * d.response δ b ∧
      (assembledDrift d (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i, b, τ)))) ≠ 0 ↔
        d.presence (mindTrace (G.state t) i) ≠ 0 ∧ d.response δ b ≠ 0)) ∧
    ∀ (i : Fin N) (t0 t1 : ℝ), 0 ≤ t0 → t0 ≤ t1 →
      (∀ s ∈ Icc t0 t1, mindActivity (G.state s) i = 0) → ∀ l,
        mindTrace (G.state t1) i l =
          mindTrace (G.state t0) i l * Real.exp (-(d.rate l) * (t1 - t0)) :=
  result_02_9_clause_5_general E.toNoise z t τ

/-- 02.12 clause 4; ORDER O04. Admission-and-adapter: E. Own conditions: a realization z, a finite
horizon H, a continuous physical candidate path x with clock histories h and endpoint flags l,
r; hrecords (h are x's own native records) and hequation (x solves the original reflected
equation on [0,H] with its focus pulse taken with closed or open left and right endpoints as l
and r select) define the candidate. Supplied step: none. Conclusion: x is the constructed
path, h the constructed timed records and its floor regulator the constructed one: changing
only the pulse endpoint convention leaves the state, regulator and records identical. Scope:
constant loading, the ordinary activity floor, empty entering records. -/
@[clause "02.12" 4]
theorem result_02_12_clause_4 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) (H : ℝ≥0)
    (x : C(HorizonTime (H : ℝ), PhysicalState N n T Λ)) (h : ClockHistories N) (l r : Bool)
    (hrecords : ∀ c, (h c).val = nativeActionHistory
      (((E.data.toPhysicalBrownianData.globalData z).toFinite H).observe x c))
    (hequation : PhysicalFixedSolution
      ((E.data.toPhysicalBrownianData.globalData z).toFinite H).horizon_nonneg
      ((E.data.toPhysicalBrownianData.globalData z).toFinite H).data
      (((E.data.toPhysicalBrownianData.globalData z).toFinite H).world.input (h false).val)
      (nativeEndpointPulse
        (((E.data.toPhysicalBrownianData.globalData z).toFinite H).observe x true) l r)
      ((E.data.toPhysicalBrownianData.globalData z).toFinite H).start.val
      ((E.data.toPhysicalBrownianData.globalData z).toFinite H).driver (physicalPathValue x)) :
    let D := (E.data.toPhysicalBrownianData.globalData z).toFinite H
    x = D.coupledPath ∧ h = D.coupledHistory ∧ D.regulator h = D.regulator D.coupledHistory :=
  result_02_12_clause_4_general E.toNoise z H x h l r hrecords hequation

/-- 02.15 clause 3; ORDER O04. Admission-and-adapter: E (its trace rate lambda_l). Own conditions:
a trace index l, a coefficient gamma=m beta a_c, a pulse height A and a duration d. Supplied
step: none. Conclusion: in the rectangular comparison z_A=A on [0,d], z_B=A on [d,2d], D4's
trace of the later word from zero, lambda int_0^t exp(-lambda(t-s)) z_B(s) ds, is zero
throughout the earlier pulse, so the backward contribution gamma int_0^(2d) z_A r_B dt is
zero. The pulses are integrable comparison inputs, not the mind's activity paths. -/
@[clause "02.15" 3]
theorem result_02_15_clause_3 (E : AdmittedExperiment Ω N n T Λ J) (l : Λ)
    (γ amplitude d : ℝ) :
    let zA : ℝ → ℝ := (Icc 0 d).indicator (fun _ ↦ amplitude)
    let zB : ℝ → ℝ := (Icc d (2 * d)).indicator (fun _ ↦ amplitude)
    let rB := pulseTrace (E.data.data.rate l) zB
    (∀ t ∈ Icc 0 d, rB t = 0) ∧ (∫ t in (0 : ℝ)..(2 * d), γ * zA t * rB t) = 0 :=
  result_02_15_clause_3_general E.toNoise l γ amplitude d

/-- 02.19 clause 2; ORDER O04. Admission-and-adapter: E (sigma, g, nu, psi). Own conditions:
transformed load arrays JL, JH for low and high fan with JL nonnegative, the probed fact f's
load matched and positive (hf, hA), the total load larger at high fan (hQ), and an activity x.
Supplied step: none. Conclusion: (i) an associate h with positive link W_hc from a present
concept (y_c>0) receives W_hc y_c of raw input, and when its net input is positive its
transformed load strictly exceeds that without the link; (ii) the pool grows by the added
load; (iii) the probe's share falls by A(Q_H-Q_L)/(P_L P_H)>0; (iv) its target does not rise,
and on a positive branch it falls strictly and its rate of approach nu(T-x) is strictly
smaller at every activity. -/
@[clause "02.19" 2]
theorem result_02_19_clause_2 (E : AdmittedExperiment Ω N n T Λ J)
    (JL JH : Fin N → ℝ) (f : Fin N) (hL : ∀ j, 0 ≤ JL j) (hf : JH f = JL f) (hA : 0 < JL f)
    (hQ : ∑ j, JL j < ∑ j, JH j) (x : ℝ) :
    let σ := E.data.data.activity.σ
    let g := E.data.data.activity.g
    let ν := E.data.data.activity.ν
    (∀ (e res : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (y : Fin N → ℝ) (h c : Fin N),
      0 < W h c → 0 < y c → 0 < rawInput e res W y h →
        rawInput e res W y h =
          rawInput e res (Function.update W h (Function.update (W h) c 0)) y h +
          W h c * y c ∧
        E.data.data.transform.ψ
          (rawInput e res (Function.update W h (Function.update (W h) c 0)) y h) <
          E.data.data.transform.ψ (rawInput e res W y h)) ∧
    pool σ JH - pool σ JL = ∑ j, JH j - ∑ j, JL j ∧
    JL f / pool σ JL - JH f / pool σ JH =
      JL f * (∑ j, JH j - ∑ j, JL j) / (pool σ JL * pool σ JH) ∧
    0 < JL f / pool σ JL - JH f / pool σ JH ∧
    normalizedTarget σ g JH f ≤ normalizedTarget σ g JL f ∧
    (0 < normalizedTarget σ g JL f →
      normalizedTarget σ g JH f < normalizedTarget σ g JL f ∧
      ν * (normalizedTarget σ g JH f - x) < ν * (normalizedTarget σ g JL f - x)) :=
  result_02_19_clause_2_general E.toNoise JL JH f hL hf hA hQ x

/-- 02.19 clause 3; ORDER O04. Admission-and-adapter: E (nu, g). Own conditions: probe load A>0,
other load K>0, added associate load Q>=0, start z and needed activity b with
z<b<T_n=A/(K+A+Q)-g, a remaining pause r and an encoding interval d. Supplied step: none.
Conclusion (F4): xbar(s)=T_n+(z-T_n)exp(-nu s) solves I from z; it is at or above b exactly
from t_n(b)=log((T_n-z)/(T_n-b))/nu; the first time after d+r at which xbar(.-d)>=b is
d+max(r,t_n(b)); dt/dT=(z-b)/(nu(T-z)(T-b))<0 and dt/dQ=A(b-z)/(nu P^2 (T-z)(T-b))>0. These
are the held comparison's times, not noisy means. -/
@[clause "02.19" 3]
theorem result_02_19_clause_3 (E : AdmittedExperiment Ω N n T Λ J)
    {A K Q z b r d : ℝ} (hA : 0 < A) (hK : 0 < K) (hQ : 0 ≤ Q) (hzb : z < b)
    (hbT : b < A / (K + A + Q) - E.data.data.activity.g) :
    let ν := E.data.data.activity.ν
    let g := E.data.data.activity.g
    let P := K + A + Q
    let Tn := A / P - g
    ReferenceEquation ν Tn (referenceActivity ν Tn z) ∧ referenceActivity ν Tn z 0 = z ∧
    (∀ s, b ≤ referenceActivity ν Tn z s ↔ passageTime ν Tn z b ≤ s) ∧
    (∀ s, (d + r ≤ s ∧ b ≤ referenceActivity ν Tn z (s - d)) ↔
      d + max r (passageTime ν Tn z b) ≤ s) ∧
    HasDerivAt (fun T' ↦ passageTime ν T' z b) ((z - b) / (ν * (Tn - z) * (Tn - b))) Tn ∧
    (z - b) / (ν * (Tn - z) * (Tn - b)) < 0 ∧
    HasDerivAt (fun Q' ↦ passageTime ν (A / (K + A + Q') - g) z b)
      (A * (b - z) / (ν * P ^ 2 * (Tn - z) * (Tn - b))) Q ∧
    0 < A * (b - z) / (ν * P ^ 2 * (Tn - z) * (Tn - b)) :=
  result_02_19_clause_3_general E.toNoise hA hK hQ hzb hbT

/-- 02.18 clause 4; ORDER O06 (repairs O04). Admission-and-adapter: C, an admitted frozen
application (experiment, horizon, verified reference, corridor control). Own conditions: the
action slot k of the instructed response, the correct orientation output and the sensory
content; a target window W from phase p to U for the correct output, (18.6): its read is
activity along the reference, its complete target bound and start take its held curve to the
action bar plus the score error by U<=H, and every rival output's target and start keep its
held curve below the bar minus the error through U; instructedRelease, the clock released
during the instructed response window, the slot's release in [p,U] on the corridor event, so
any remaining pause delay is inside U; and sensoryMargin, the sensory reference maximum plus
the state error below the awareness bar on [0,H] (a_s+E_x<alpha). Supplied step: none; the
score window is derived. Conclusion: with probability at least 1-eps the native action in slot
k is the correct output at a time in [p,U] and the sensory activity stays below awareness
throughout [0,H]. -/
@[clause "02.18" 4]
theorem result_02_18_clause_4 (C : AdmittedFrozen Ω N n T Λ J) (k : ℕ)
    (correct sensory : Fin N) {p U : ℝ} (W : TargetWindow C.run correct p U)
    (instructedRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory)) +
        C.run.control.error < C.run.data.reads.awarenessBar) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act k correct p U ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl sensory)) <
          C.run.data.reads.awarenessBar} :=
  result_02_18_clause_4_general C.toNoise k correct sensory W instructedRelease sensoryMargin

/-- 02.18 clause 5; ORDER O06 (repairs O04). Admission-and-adapter: C. Own conditions: those of
clause 4 (slot k, correct, sensory, W, instructedRelease, sensoryMargin) and eps<1/3 for the
control's failure eps. Supplied step: none. Conclusion: P(correct act in slot k)>=1-eps>1/2;
the unseen event, sensory activity below awareness throughout [0,H], has positive probability;
and P(correct | unseen)>=1-eps/(1-eps)>1/2: the forced orientation choice is above chance
among trials with no sensory awareness, the visibility read being the sensory content's own
awareness, with the response released anywhere in the instructed window. -/
@[clause "02.18" 5]
theorem result_02_18_clause_5 (C : AdmittedFrozen Ω N n T Λ J) (k : ℕ)
    (correct sensory : Fin N) {p U : ℝ} (W : TargetWindow C.run correct p U)
    (instructedRelease : ∀ z ∈ C.run.good,
      p ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U)
    (sensoryMargin : ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl sensory)) +
        C.run.control.error < C.run.data.reads.awarenessBar)
    (hε : C.run.control.failure < 1/3) :
    let ε := C.run.control.failure
    let correctAct := C.run.act k correct p U
    let unseen := {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl sensory)) <
        C.run.data.reads.awarenessBar}
    1 - ε ≤ C.run.data.μ.real correctAct ∧ 1/2 < C.run.data.μ.real correctAct ∧
      0 < C.run.data.μ.real unseen ∧
      1 - ε / (1 - ε) ≤ C.run.data.μ.real (correctAct ∩ unseen) / C.run.data.μ.real unseen ∧
      1/2 < C.run.data.μ.real (correctAct ∩ unseen) / C.run.data.μ.real unseen :=
  result_02_18_clause_5_general C.toNoise k correct sensory W instructedRelease sensoryMargin hε

/-- 02.15 clause 1; ORDER O04. Admission-and-adapter: CF, CB, admitted frozen applications for the
forward- and backward-eligible opportunity populations, each with its verified reference and
corridor control. Own conditions: action slots kF, kB; distinct neighbouring words forward,
backward; measurable opportunity events EF, EB of masses aF, aB, with corridor failure at most
aF eps and aB eps on them (hbadF, hbadB); the opportunity margin (aF+aB)(1-eps)>1; in each
population a target window WF, WB from phase p to U for the forward word (output read equal to
activity along the reference; its complete target bound and start reach the action bar plus
the score error by U; every other output, the backward word included, stays below the bar
minus the error through U); and (15.3)'s remaining native pause: on each opportunity's
corridor part the slot's release lies in [p,U] (pauseF, pauseB). Supplied step: none; the
score windows are derived from the target windows. Conclusion: CRP(-1), the probability that
the backward word is next, is below CRP(+1), the probability that the forward word is next. -/
@[clause "02.15" 1]
theorem result_02_15_clause_1 (CF CB : AdmittedFrozen Ω N n T Λ J)
    (kF kB : ℕ) (forward backward : Fin N) (hne : forward ≠ backward)
    (EF EB : Set Ω) (hEF : MeasurableSet EF) (hEB : MeasurableSet EB)
    {aF aB ε pF UF pB UB : ℝ}
    (hF : CF.run.data.μ.real EF = aF) (hB : CB.run.data.μ.real EB = aB)
    (hbadF : CF.run.data.μ.real (EF ∩ CF.run.goodᶜ) ≤ aF*ε)
    (hbadB : CB.run.data.μ.real (EB ∩ CB.run.goodᶜ) ≤ aB*ε)
    (opportunityMargin : 1 < (aF+aB)*(1-ε))
    (WF : TargetWindow CF.run forward pF UF) (WB : TargetWindow CB.run forward pB UB)
    (pauseF : ∀ z ∈ EF ∩ CF.run.good,
      pF ≤ (CF.run.schedule z).release kF ∧ (CF.run.schedule z).release kF ≤ UF)
    (pauseB : ∀ z ∈ EB ∩ CB.run.good,
      pB ≤ (CB.run.schedule z).release kB ∧ (CB.run.schedule z).release kB ≤ UB) :
    CB.run.data.μ.real (CB.run.label kB backward) <
      CF.run.data.μ.real (CF.run.label kF forward) :=
  result_02_15_clause_1_general CF.toNoise CB.toNoise kF kB forward backward hne EF EB hEF hEB hF
    hB hbadF hbadB opportunityMargin WF WB pauseF pauseB

/-- 02.20 clause 3 (the sharp corridor (RP9)–(RP10), with RP5–RP8); ORDER O20.
Admission-and-adapter: experiment (constant noise, its loading matrix rows on independent Brownian
sources) from a fixed start s₀ (fixed initial information). Own conditions: H > 0; for every
coordinate c an allowance ϖ_c > 0 and a bound G_c on its loading row's Euclidean norm, the activity,
link and value allowances at most ϖ_x, ϖ_W, ϖ_v (each ≥ 0); a measurable event E_u of mass at least
1 − ε_u on which the run's input stays in a region U through H (the world premise); the box
(activities in [0,X], traces in [0,X_r] with X ≤ X_r and the start's traces at most X_r, links
within ρ_W and values within ρ_v of the start's), the trace rates at most λ_* ≥ 0, K_W, K_v ≥ 0
bounding the absolute II and III drift coordinates on the box at every input of the region and every
binary focus, and the closure inequalities K_W·H + ϖ_W < ρ_W, K_v·H + ϖ_v < ρ_v, max(x_i(0), 1 − g)
+ 2ϖ_x ≤ X (RP7); the held comparison: a declared input ū in the region U and binary attention q̄,
and activities x̄ from x̄₀ (0 ≤ x̄₀ᵢ, max(x̄₀ᵢ, 1 − g) ≤ X, |xᵢ(0) − x̄₀ᵢ| ≤ d₀) equal to the
exponential convolution of their own held targets (links, values and traces held at the start's; the
held targets integrable); L_u, L_q, L_v ≥ 0 bounding the drive's change in input, binary attention
and value at the start's value, L_R ≥ 0 the residue's at the start's trace, L_ψ ≥ 0 the transform's
on the raw inputs of box states; and on every realization of E_u the input and attention
discrepancies Δ_u, Δ_q (the convolutions ν∫₀ᵗe^{−ν(t−w)}‖u − ū‖, and the same for the run's native
focus pulse against q̄, both integrable). Supplied step: none; reflection, both writers, value
learning, traces and the native focus are the run's own. Conclusion, with ε_W = K_W·H + ϖ_W, ε_v =
K_v·H + ϖ_v, ε_r = min(X_r, λ_*X_r H), L_T = N·L_ψ/σ, L_* = (L_ψ/σ)Σ_{ℓ,j}|W⁰_{ℓj}|, ε_T = L_T[(L_v
ε_v + L_R ε_r + N·X·ε_W)(1 − e^{−νH}) + L_u Δ_u + L_q Δ_q] and ε_x = (d₀ + 2ϖ_x + ε_T)e^{νL_*H}
(RP9): on one measurable event of mass at least 1 − min(1, ε_u + Σ over coordinates with a nonzero
row of 2·exp(−ϖ_c²/(2G_c²H))) (RP6), at every time of [0,H] every activity is within ε_x of its held
comparison, every link within ε_W, value within ε_v and trace within ε_r of the start's (RP7), and
each score S (S = O, Y in turn, or any read of activity and value array) whose activity and
value-array Lipschitz constants on the box are L_Sx, L_Sv is within L_Sx·ε_x + L_Sv·ε_v of its held
value S(x̄, v⁰) (RP10). At constant noise this is the corner; on the mind's own noise,
result_02_20_clause_3_state. -/
@[clause "02.20" 3]
theorem result_02_20_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ)
    (hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0} (hH : 0 < H)
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 εu : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalBrownianData.globalData z).input s ∈ Ureg)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalBrownianData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalBrownianData.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
          experiment.data.toPhysicalBrownianData.data.activity.g
          (assembledInputs experiment.data.toPhysicalBrownianData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalBrownianData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalBrownianData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalBrownianData.globalData z).input w - ub w‖) volume 0 H)
    (hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalBrownianData.globalData z).pulse w - qb w‖) volume 0 H)
    (hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalBrownianData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalBrownianData.globalData z).input w - ub w‖ ≤ Δu)
    (hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalBrownianData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalBrownianData.globalData z).pulse w - qb w‖ ≤ Δq) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ν := d.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ
    let Lstar := Lψ / d.activity.σ * ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    let εx := (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H)
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        let st := (experiment.data.toPhysicalBrownianData.globalData z).state t
        (∀ i, |mindActivity st i - xb t i| ≤ εx) ∧
        (∀ i j, |mindRelation st i j - mindRelation s0.val i j| ≤ εW) ∧
        (∀ i b τ, |mindValue st i b τ - mindValue s0.val i b τ| ≤ εv) ∧
        (∀ i l, |mindTrace st i l - mindTrace s0.val i l| ≤ εr) ∧
        ∀ (Sc : ℝ → (Fin n → T → ℝ) → ℝ) (LSx LSv : ℝ), 0 ≤ LSx → 0 ≤ LSv →
          (∀ i x x' (v : Fin n → T → ℝ), 0 ≤ x → x ≤ X → 0 ≤ x' → x' ≤ X →
            (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ ρv) →
            |Sc x v - Sc x' (mindValue s0.val i)| ≤
              LSx * |x - x'| + LSv * ‖v - mindValue s0.val i‖) →
          ∀ i, |Sc (mindActivity st i) (mindValue st i) - Sc (xb t i) (mindValue s0.val i)| ≤
            LSx * εx + LSv * εv :=
  admitted_sharp_corridor experiment s0 hstart hH ϖ Gd hϖ hGd hϖx hϖW hϖv hϖx0 hϖW0 hϖv0 Eu hEu
    hEuμ hEuU hXr hr0 hlam0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx ub qb xb0 xb hub hqb hxb0 hTbi hxb
    hd0 hLD hLR hLψ hLu0 hLq0 hLv0 hLR0 hLψ0 hui hqi hΔu hΔq

/-- 02.20 clause 3 (the sharp corridor (RP9)–(RP10), with RP5–RP8), on the mind's own noise; ORDER
O24 (O23 closed on the corridor's event). Admission-and-adapter: experiment on the mind's own noise
(StateExperiment: an admitted instance whose noise amplitude reads its state, input and focus, C3,
with its ground, world, square-integrable start, the bridge's truncation radius and input clamp, and
each row's loading bound over the truncation) from a fixed start s₀ (fixed initial information). Own
conditions: a horizon H; for every coordinate c an allowance ϖ_c > 0 and a bound G_c on the
Euclidean norm of its loading row at every physical state of the box, every nonnegative input of the
region U and every binary focus (the Claim's box), the activity, link and value allowances at most
ϖ_x, ϖ_W, ϖ_v (each ≥ 0); a measurable event E_u of mass at least 1 − ε_u on which the run's input
stays in a region U through H (the world premise); the box (activities in [0,X], traces in [0,X_r]
with X ≤ X_r and the start's traces at most X_r, links within ρ_W and values within ρ_v of the
start's), the trace rates at most λ_* ≥ 0, K_W, K_v ≥ 0 bounding the absolute II and III drift
coordinates on the box at every input of the region and every binary focus, and the closure
inequalities K_W·H + ϖ_W < ρ_W, K_v·H + ϖ_v < ρ_v, max(x_i(0), 1 − g) + 2ϖ_x ≤ X (RP7); the held
comparison: a declared input ū in the region U and binary attention q̄, and activities x̄ from x̄₀
(0 ≤ x̄₀ᵢ, max(x̄₀ᵢ, 1 − g) ≤ X, |xᵢ(0) − x̄₀ᵢ| ≤ d₀) equal to the exponential convolution of their
own held targets (links, values and traces held at the start's; the held targets integrable); L_u,
L_q, L_v ≥ 0 bounding the drive's change in input, binary attention and value at the start's value,
L_R ≥ 0 the residue's at the start's trace, L_ψ ≥ 0 the transform's on the raw inputs of box states;
and on every realization of E_u the input and attention discrepancies Δ_u, Δ_q (the convolutions
ν∫₀ᵗe^{−ν(t−w)}‖u − ū‖, and the same for the run's native focus pulse against q̄, both integrable);
the horizon within the experiment's, the box strictly inside the truncation's ball and U within its
clamp. Supplied step: none; reflection, both writers, value learning, traces and the native focus
are the run's own. Conclusion, with ε_W = K_W·H + ϖ_W, ε_v = K_v·H + ϖ_v, ε_r = min(X_r, λ_*X_r H),
L_T = N·L_ψ/σ, L_* = (L_ψ/σ)Σ_{ℓ,j}|W⁰_{ℓj}|, ε_T = L_T[(L_v ε_v + L_R ε_r + N·X·ε_W)(1 − e^{−νH}) +
L_u Δ_u + L_q Δ_q] and ε_x = (d₀ + 2ϖ_x + ε_T)e^{νL_*H} (RP9): on one measurable event of mass at
least 1 − min(1, ε_u + Σ over coordinates with a nonzero bound G_c of 2·exp(−ϖ_c²/(2G_c²H))) (RP6,
each row's innovation, cut where its loading exceeds G_c, has the exponential maximal bound; a row
with zero bound drives nothing), the run is the mind's run on its own noise through H (`OnOwnNoise`:
the bridge's state, its noise the instance's amplitude at its own state, input and focus; the run
stays in the box, so the truncation's exit lies outside the event, `corridor_own`) and at every time
of [0,H] every activity is within ε_x of its held comparison, every link within ε_W, value within
ε_v and trace within ε_r of the start's (RP7), and each score S (S = O, Y in turn, or any read of
activity and value array) whose activity and value-array Lipschitz constants on the box are L_Sx,
L_Sv is within L_Sx·ε_x + L_Sv·ε_v of its held value S(x̄, v⁰) (RP10). -/
@[clause "02.20" 3]
theorem result_02_20_clause_3_state (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ)
    (hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0}
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 εu : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalNoiseData.globalData z).input s ∈ Ureg)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalNoiseData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalNoiseData.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalNoiseData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖) volume 0 H)
    (hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖) volume 0 H)
    (hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖ ≤ Δu)
    (hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖ ≤ Δq)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val X Xr ρW ρv x → ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ Ureg →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hHE : H ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val X Xr ρW ρv x → ‖x‖ < experiment.radius)
    (hUR : ∀ u ∈ Ureg, ‖u‖ ≤ experiment.inputBound) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ν := d.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ
    let Lstar := Lψ / d.activity.σ * ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    let εx := (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H)
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, experiment.OnOwnNoise z H ∧ ∀ t ∈ Icc (0 : ℝ) H,
        let st := (experiment.data.toPhysicalNoiseData.globalData z).state t
        (∀ i, |mindActivity st i - xb t i| ≤ εx) ∧
        (∀ i j, |mindRelation st i j - mindRelation s0.val i j| ≤ εW) ∧
        (∀ i b τ, |mindValue st i b τ - mindValue s0.val i b τ| ≤ εv) ∧
        (∀ i l, |mindTrace st i l - mindTrace s0.val i l| ≤ εr) ∧
        ∀ (Sc : ℝ → (Fin n → T → ℝ) → ℝ) (LSx LSv : ℝ), 0 ≤ LSx → 0 ≤ LSv →
          (∀ i x x' (v : Fin n → T → ℝ), 0 ≤ x → x ≤ X → 0 ≤ x' → x' ≤ X →
            (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ ρv) →
            |Sc x v - Sc x' (mindValue s0.val i)| ≤
              LSx * |x - x'| + LSv * ‖v - mindValue s0.val i‖) →
          ∀ i, |Sc (mindActivity st i) (mindValue st i) - Sc (xb t i) (mindValue s0.val i)| ≤
            LSx * εx + LSv * εv := by
  intro d ν εW εv εr LT Lstar εT εx
  obtain ⟨good, hgm, hgsub, hgμ, hown⟩ := experiment.corridor_own s0 hstart hHE ϖ Gd hϖ hGd hϖx
    hϖW hϖv hXr hr0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx hboxR hUR (fun _ ↦ H)
    (fun _ ↦ ⟨H.coe_nonneg, le_rfl⟩) Eu hEu hEuμ hEuU
  have hcorr := sharp_corridor_of_event experiment.toNoise s0 hstart ϖ hϖx hϖW hϖv
    hϖx0 hϖW0 hϖv0 Eu hEuU hXr hr0 hlam0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx ub qb xb0 xb hub hqb
    hxb0 hTbi hxb hd0 hLD hLR hLψ hLu0 hLq0 hLv0 hLR0 hLψ0 hui hqi hΔu hΔq good hgsub
    fun z hz ↦ (hown z hz).2
  refine ⟨good, hgm, hgμ, fun z hz ↦ ⟨?_, hcorr z hz⟩⟩
  have h := (hown z hz).1
  rwa [Real.toNNReal_coe] at h

/-- 02.20 clause 4 (RP12); ORDER O04. Admission-and-adapter: C. Own conditions: a family F_k of
signed quantities of the state path, the attention score paths and the output score paths;
verified sensitivities LS_k, LY_k, LO_k in the uniform norms on [0,H] (sensitivity); and the
margin F_k(reference)>LS_k E+LY_k E_Y+LO_k E_O with the computed state and score errors
(margin). Supplied step: none. Conclusion: with probability at least 1-eps every F_k is
positive on the actual run at once, on the one corridor event; no further union bound is
spent. -/
@[clause "02.20" 4]
theorem result_02_20_clause_4 (C : AdmittedFrozen Ω N n T Λ J) {ι : Type*}
    (F : ι → (ℝ → MindState (Fin N) n T Λ) → (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → ℝ)
    (LS LY LO : ι → ℝ)
    (sensitivity : ∀ k x x' Y Y' O O' (eS eY eO : ℝ),
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ j, |x t j - x' t j| ≤ eS) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |Y i t - Y' i t| ≤ eY) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |O i t - O' i t| ≤ eO) →
      |F k x Y O - F k x' Y' O'| ≤ LS k * eS + LY k * eY + LO k * eO)
    (margin : ∀ k, LS k * C.run.control.error + LY k * C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz +
        LO k * C.run.error <
      F k (fun t ↦ C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t)
        (frozenScoreReference C.run.reference C.run.data.reads.attention)
        (frozenScoreReference C.run.reference C.run.data.reads.output)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k,
      0 < F k (fun t ↦ (C.run.data.toPhysicalBrownianData.globalData z).state t)
        (frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.attention z)
        (frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.output z)} :=
  result_02_20_clause_4_general C.toNoise F LS LY LO sensitivity margin

/-- 02.20 clause 5 (RP13, counts); ORDER O04. Admission-and-adapter: C. Own conditions: a finite
set of contents, a level and an interval [t0,t1] inside [0,H]. Supplied step: none.
Conclusion: with probability at least 1-eps the number of those contents whose actual activity
stays at or above the level throughout the interval lies between the reference counts at the
level raised and lowered by the state error. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_counts (C : AdmittedFrozen Ω N n T Λ J)
    (items : Finset (Fin N))
    {level t0 t1 : ℝ} (hwindow : Icc t0 t1 ⊆ Icc 0 (C.run.horizon : ℝ)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level + C.run.control.error ≤ C.run.refAct i t)).card ≤
        (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i)))).card ∧
      (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i)))).card ≤
        (items.filter (fun i ↦ ∀ t ∈ Icc t0 t1,
          level - C.run.control.error ≤ C.run.refAct i t)).card} :=
  result_02_20_clause_5_counts_general C.toNoise items hwindow

/-- 02.20 clause 5 (RP13, lead); ORDER O04. Admission-and-adapter: C. Own conditions: contents i,
j and times s, t in [0,H] with the reference lead xbar_i-xbar_j increasing from s to t by more
than four state errors (hm). Supplied step: none. Conclusion: with probability at least 1-eps
the actual lead at t exceeds that at s; this is net growth, not growth throughout the
interval. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_lead (C : AdmittedFrozen Ω N n T Λ J) (i j : Fin N) {s t : ℝ}
    (hs : s ∈ Icc 0 (C.run.horizon : ℝ)) (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (hm : 4 * C.run.control.error <
      (C.run.refAct i t - C.run.refAct j t) - (C.run.refAct i s - C.run.refAct j s)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (C.run.data.toPhysicalBrownianData.globalData z).state s (.inr (.inl i)) -
          (C.run.data.toPhysicalBrownianData.globalData z).state s (.inr (.inl j)) <
        (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i)) -
          (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl j))} :=
  result_02_20_clause_5_lead_general C.toNoise i j hs ht hm

/-- 02.20 clause 5 (RP14, first action); ORDER O04. Admission-and-adapter: C. Own conditions: an
output j whose reference action score at H exceeds the action bar plus the output error
(hwinner), and every other output's reference score below the bar minus that error on [0,H]
(hrivals). Supplied step: none. Conclusion: with probability at least 1-eps the first native
action, searched from zero, is j at a time in [0,H]. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_first_action (C : AdmittedFrozen Ω N n T Λ J) (j : Fin N)
    (hout : C.run.data.reads.outputs j = true)
    (hwinner : C.run.data.reads.actionBar + C.run.error < C.run.score j C.run.horizon)
    (hrivals : ∀ k, k ≠ j → C.run.data.reads.outputs k = true → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.score k t < C.run.data.reads.actionBar - C.run.error) :
    1 - C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 j 0 C.run.horizon) :=
  result_02_20_clause_5_first_action_general C.toNoise j hout hwinner hrivals

/-- 02.20 clause 5 (RP14, first focus); ORDER O04. Admission-and-adapter: C. Own conditions: a
content j whose reference joint focus read min(x-alpha, Y-iota) at H exceeds max(E,E_Y), the
state and attention errors (hwinner), and every other content's reference joint read below
-max(E,E_Y) on [0,H] (hrivals). Supplied step: none. Conclusion: with probability at least
1-eps the first native focus, searched from zero, is j at a time in [0,H]; awareness and the
attention score both count. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_first_focus (C : AdmittedFrozen Ω N n T Λ J) (j : Fin N)
    (hwinner : max C.run.control.error (C.run.control.scoreError C.run.data.reads.attention
        C.experiment.admission.attention_lipschitz) < C.run.refFocus j C.run.horizon)
    (hrivals : ∀ k, k ≠ j → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      C.run.refFocus k t < -max C.run.control.error (C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∃ t ∈ Icc 0 (C.run.horizon : ℝ),
      (((C.run.data.toPhysicalBrownianData.globalData z).native C.run.horizon true).search
        0).event = some (t, j)} :=
  result_02_20_clause_5_first_focus_general C.toNoise j hwinner hrivals

/-- 02.20 clause 5 (RP15-RP16, arrival); ORDER O04. Admission-and-adapter: C. Own conditions: a
content i whose complete target along the verified reference is the constant T on (0,H]
(hconst), a level theta with the reference start below theta-E (hlow) and theta+E<T (hup) for
the state error E, and the raised passage time within H (hH). Supplied step: none. Conclusion:
t_ref-t_minus=log(1+E/(T-theta))/nu and t_plus-t_ref=-log(1-E/(T-theta))/nu; with probability
at least 1-eps the actual activity reaches theta in [0,H] and its first such time lies in
[t_minus,t_plus]; hitting times are censored to [0,H]. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_arrival (C : AdmittedFrozen Ω N n T Λ J) (i : Fin N)
    {Tr ϑ : ℝ}
    (hconst : ∀ s ∈ Ioc 0 (C.run.horizon : ℝ), C.run.reference.target i s = Tr)
    (hlow : C.run.refAct i 0 < ϑ - C.run.control.error)
    (hup : ϑ + C.run.control.error < Tr)
    (hH : passageTime C.run.data.toPhysicalBrownianData.data.activity.ν Tr (C.run.refAct i 0)
      (ϑ + C.run.control.error) ≤ C.run.horizon) :
    let ν := C.run.data.toPhysicalBrownianData.data.activity.ν
    let E := C.run.control.error
    let x0 := C.run.refAct i 0
    let tm := passageTime ν Tr x0 (ϑ - E)
    let tp := passageTime ν Tr x0 (ϑ + E)
    let tr := passageTime ν Tr x0 ϑ
    tr - tm = Real.log (1 + E / (Tr - ϑ)) / ν ∧ tp - tr = -Real.log (1 - E / (Tr - ϑ)) / ν ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i))}.Nonempty ∧
      tm ≤ sInf {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i))} ∧
      sInf {t | t ∈ Icc 0 (C.run.horizon : ℝ) ∧
        ϑ ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl i))} ≤ tp} :=
  result_02_20_clause_5_arrival_general C.toNoise i hconst hlow hup hH

/-- 02.18 clause 3; ORDER O04. Admission-and-adapter: E (nu, sigma, g). Own conditions: the other
contents' nonnegative transformed loads, the light content, its gain a>0, a level>0 (alpha, or
alpha minus or plus E_x for the live band), an exposure d>0 with g+level/F<1 for F=1-exp(-nu
d), and the range bounds nu d<=dt, gF/level<=dg and g+level/F<=dn<1. Supplied step: none.
Conclusion: with K=sigma plus the other loads, the held-target peak after d from rest, the
light's own load aI included in the complete pool, reaches the level exactly when
I>=I0=(K/a)(g+level/F)/(1-g-level/F) (18.3); I0 d/(K level/(a nu))=(nu
d/F)(1+gF/level)/(1-g-level/F) (18.4); and it lies in [1, exp(dt)(1+dg)/(1-dn)] (18.5). -/
@[clause "02.18" 3]
theorem result_02_18_clause_3 (E : AdmittedExperiment Ω N n T Λ J) (load : Fin N → ℝ)
    (light : Fin N) (hload : ∀ j, 0 ≤ load j) {a level d δt δg δn : ℝ} (ha : 0 < a)
    (hl : 0 < level) (hd : 0 < d)
    (hrange : E.data.data.activity.g +
      level / (1 - Real.exp (-E.data.data.activity.ν * d)) < 1)
    (hδt : E.data.data.activity.ν * d ≤ δt)
    (hδg : E.data.data.activity.g * (1 - Real.exp (-E.data.data.activity.ν * d)) / level ≤ δg)
    (hδn : E.data.data.activity.g + level / (1 - Real.exp (-E.data.data.activity.ν * d)) ≤ δn)
    (hδn1 : δn < 1) :
    let ν := E.data.data.activity.ν
    let σ := E.data.data.activity.σ
    let g := E.data.data.activity.g
    let F := 1 - Real.exp (-ν * d)
    let K := σ + ∑ j ∈ Finset.univ \ {light}, load j
    let I0 := K / a * (g + level / F) / (1 - g - level / F)
    (∀ I, 0 ≤ I → (level ≤ referenceActivity ν
      (normalizedTarget σ g (Function.update load light (a * I)) light) 0 d ↔ I0 ≤ I)) ∧
    I0 * d / (K * level / (a * ν)) = ν * d / F * ((1 + g * F / level) / (1 - g - level / F)) ∧
    1 ≤ I0 * d / (K * level / (a * ν)) ∧
    I0 * d / (K * level / (a * ν)) ≤ Real.exp δt * (1 + δg) / (1 - δn) :=
  result_02_18_clause_3_general E.toNoise load light hload ha hl hd hrange hδt hδg hδn hδn1


/-- 02.16 clause 2; ORDER O04. Admission-and-adapter: E (its learning rate eta_b at the aversive
element b and its horizon tau). Own conditions: the light's coefficient pL>0, the companion's
q>0, the light-alone squared presence QS>=0, the test time T>=0; a continuous nonnegative
presence profile h and an integrable nonnegative delivery R that is zero off m>=1 pairwise
disjoint shock intervals [a_j,a_j+len_j] inside [0,T]; on each, lower bounds h_j>0 and R_j>0
and feedback bounds 0<B_j^-<=B(s,T)<=B_j^+. Supplied step: none. Conclusion (16.3): with the
learned factor z_Q(T)=eta int_0^T h R exp(-eta Q B) of (16.2), the closed-form D_v=eta pL
sum_j len_j h_j R_j exp(-eta QS B_j^+)(1-exp(-eta q^2 B_j^-)) is strictly positive and
v_L^S-v_L^C=pL(z_QS-z_(QS+q^2)) is at least D_v. -/
@[clause "02.16" 2]
theorem result_02_16_clause_2 (E : AdmittedExperiment Ω N n T Λ J) (b : Fin n) (τ : T)
    {pL q QS Tt : ℝ} (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS) (hT : 0 ≤ Tt)
    {h R : ℝ → ℝ} (hh : Continuous h) (hR : IntervalIntegrable R volume 0 Tt)
    (hRnn : ∀ s, 0 ≤ R s) (hhnn : ∀ s, 0 ≤ h s)
    {m : ℕ} (a len hj Rj Bminus Bplus : Fin m → ℝ) (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ a j ∧ a j + len j ≤ Tt)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Icc (a j) (a j + len j)) (Icc (a k) (a k + len k)))
    (hoff : ∀ s ∈ Icc 0 Tt, (∀ j, s ∉ Icc (a j) (a j + len j)) → R s = 0)
    (hbounds : ∀ j, ∀ s ∈ Icc (a j) (a j + len j), hj j ≤ h s ∧ Rj j ≤ R s ∧
      Bminus j ≤ shockFeedback (E.data.data.τ τ) h Tt s ∧
        shockFeedback (E.data.data.τ τ) h Tt s ≤ Bplus j)
    (hhj : ∀ j, 0 < hj j) (hRj : ∀ j, 0 < Rj j) (hB : ∀ j, 0 < Bminus j) (hm : 0 < m) :
    let η := E.data.data.η b
    let Dv := η * pL * ∑ j, len j * hj j * Rj j * Real.exp (-η * QS * Bplus j) *
      (1 - Real.exp (-η * q ^ 2 * Bminus j))
    0 < Dv ∧ Dv ≤ pL * learnedFactor η (E.data.data.τ τ) h R Tt QS -
      pL * learnedFactor η (E.data.data.τ τ) h R Tt (QS + q ^ 2) :=
  result_02_16_clause_2_general E.toNoise b τ hpL hq hQS hT hh hR hRnn hhnn a len hj Rj Bminus
    Bplus hlen hin hdisj hoff hbounds hhj hRj hB hm

/-- 02.19 clause 4 (F9); ORDER O04. Admission-and-adapter: CH, CL, admitted frozen applications
for the high- and low-fan conditions. Own conditions: action slots and answers; fan target
windows WH, WL (the held comparison's constant target and start at encoding onset d, an
activity-sensitive read strictly increasing with read(b-+)=bar-+E, competitors' reference
scores below bar-E, the remaining-pause bounds d+r-<=release<=d+r+, and U<=H); measurable
correct-trial groups of positive mass containing the certified window; square-integrable
latency with conditional second moments at most M^2. Supplied step: none; the fan score
windows are derived from the held comparison. Conclusion: L_n(1-eps_n)<=mu_n<=U_n+M_n
sqrt(eps_n) for each condition, with L_n=d+max(r-,t(b-)), U_n=d+max(r+,t(b+)) at the held
target; and L_H(1-eps_H)>U_L+M_L sqrt(eps_L) gives mu_L<mu_H. Permanent absence scores zero
latency; completion is not asserted. -/
@[clause "02.19" 4]
theorem result_02_19_clause_4 (CH CL : AdmittedFrozen Ω N n T Λ J) (kH kL : ℕ)
    (iH iL : Fin N) (WH : FanTargetWindow CH.run kH iH) (WL : FanTargetWindow CL.run kL iL)
    (correctH correctL : Set Ω) (hcH : MeasurableSet correctH) (hcL : MeasurableSet correctL)
    (hpH : 0 < CH.run.data.μ.real correctH) (hpL : 0 < CL.run.data.μ.real correctL)
    (scoredH : CH.run.act kH iH
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
        WH.target WH.start WH.bminus))
      (WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
        WH.target WH.start WH.bplus)) ⊆ correctH)
    (scoredL : CL.run.act kL iL
      (WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bminus))
      (WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bplus)) ⊆ correctL)
    (tailH : MemLp (CH.run.latency kH) 2 (cond CH.run.data.μ correctH))
    (tailL : MemLp (CL.run.latency kL) 2 (cond CL.run.data.μ correctL))
    {MH ML : ℝ} (hMH : 0 ≤ MH) (hML : 0 ≤ ML)
    (momentH : (∫ z, CH.run.latency kH z ^ 2 ∂(cond CH.run.data.μ correctH)) ≤ MH ^ 2)
    (momentL : (∫ z, CL.run.latency kL z ^ 2 ∂(cond CL.run.data.μ correctL)) ≤ ML ^ 2) :
    let LH := WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
      WH.target WH.start WH.bminus)
    let UH := WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
      WH.target WH.start WH.bplus)
    let LL := WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
      WL.target WL.start WL.bminus)
    let UL := WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
      WL.target WL.start WL.bplus)
    let μH := ∫ z, CH.run.latency kH z ∂(cond CH.run.data.μ correctH)
    let μL := ∫ z, CL.run.latency kL z ∂(cond CL.run.data.μ correctL)
    (LH * (1 - CH.run.control.failure) ≤ μH ∧ μH ≤ UH + MH * Real.sqrt CH.run.control.failure) ∧
    (LL * (1 - CL.run.control.failure) ≤ μL ∧ μL ≤ UL + ML * Real.sqrt CL.run.control.failure) ∧
    (UL + ML * Real.sqrt CL.run.control.failure < LH * (1 - CH.run.control.failure) →
      μL < μH) :=
  result_02_19_clause_4_general CH.toNoise CL.toNoise kH kL iH iL WH WL correctH correctL hcH hcL
    hpH hpL scoredH scoredL tailH tailL hMH hML momentH momentL

/-- 02.19 clause 1; ORDER O04. Admission-and-adapter: CH, CL as in clause 4. Own conditions: those
of clause 4; the held targets in (F2)'s pool form A/(K+A+Q_n)-g with A>0, K>0, 0<=Q_L<Q_H and
the same g; and the strict F9 gap L_H(1-eps_H)>U_L+M_L sqrt(eps_L) (meanMargin). Supplied
step: none. Conclusion: the extra associates lower the probed fact's held target, T_H<T_L, and
the mean correct recognition time conditional on the correct group is longer at the higher
fan, mu_L<mu_H; either fan can be the one increased. -/
@[clause "02.19" 1]
theorem result_02_19_clause_1 (CH CL : AdmittedFrozen Ω N n T Λ J) (kH kL : ℕ)
    (iH iL : Fin N) (WH : FanTargetWindow CH.run kH iH) (WL : FanTargetWindow CL.run kL iL)
    {A K QH QL : ℝ} (hA : 0 < A) (hK : 0 < K) (hQL : 0 ≤ QL) (hQ : QL < QH)
    (hTH : WH.target = A / (K + A + QH) - CH.run.data.toPhysicalBrownianData.data.activity.g)
    (hTL : WL.target = A / (K + A + QL) - CL.run.data.toPhysicalBrownianData.data.activity.g)
    (hg : CH.run.data.toPhysicalBrownianData.data.activity.g =
      CL.run.data.toPhysicalBrownianData.data.activity.g)
    (correctH correctL : Set Ω) (hcH : MeasurableSet correctH) (hcL : MeasurableSet correctL)
    (hpH : 0 < CH.run.data.μ.real correctH) (hpL : 0 < CL.run.data.μ.real correctL)
    (scoredH : CH.run.act kH iH
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
        WH.target WH.start WH.bminus))
      (WH.d + max WH.rplus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
        WH.target WH.start WH.bplus)) ⊆ correctH)
    (scoredL : CL.run.act kL iL
      (WL.d + max WL.rminus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bminus))
      (WL.d + max WL.rplus (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bplus)) ⊆ correctL)
    (tailH : MemLp (CH.run.latency kH) 2 (cond CH.run.data.μ correctH))
    (tailL : MemLp (CL.run.latency kL) 2 (cond CL.run.data.μ correctL))
    {MH ML : ℝ} (hMH : 0 ≤ MH) (hML : 0 ≤ ML)
    (momentH : (∫ z, CH.run.latency kH z ^ 2 ∂(cond CH.run.data.μ correctH)) ≤ MH ^ 2)
    (momentL : (∫ z, CL.run.latency kL z ^ 2 ∂(cond CL.run.data.μ correctL)) ≤ ML ^ 2)
    (meanMargin : WL.d + max WL.rplus
        (passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
          WL.target WL.start WL.bplus) + ML * Real.sqrt CL.run.control.failure <
      (WH.d + max WH.rminus (passageTime CH.run.data.toPhysicalBrownianData.data.activity.ν
        WH.target WH.start WH.bminus)) * (1 - CH.run.control.failure)) :
    WH.target < WL.target ∧
      (∫ z, CL.run.latency kL z ∂(cond CL.run.data.μ correctL)) <
        ∫ z, CH.run.latency kH z ∂(cond CH.run.data.μ correctH) :=
  result_02_19_clause_1_general CH.toNoise CL.toNoise kH kL iH iL WH WL hA hK hQL hQ hTH hTL hg
    correctH correctL hcH hcL hpH hpL scoredH scoredL tailH tailL hMH hML momentH momentL
    meanMargin


/-- 02.18 clause 2; ORDER O04. Admission-and-adapter: CC, CI, admitted frozen applications for the
congruent and incongruent target trials, each run starting at target onset. Own conditions:
the correct outputs; first-action target windows WC, WI built as in 02.19's fan window at slot
0 (the held comparison of (18.2): constant correct target T from start s in the congruent case
and 0 in the incongruent case, an activity read strictly increasing with read(b-+)=bar-+E,
rival reference scores below bar-E, and the native release zero within the pause bounds); the
live separation (18.2), the congruent window's upper end below the incongruent window's lower
end (separation); measurable correct-trial groups of positive mass containing the windows,
square-integrable latencies with conditional second moments at most M^2, and (13.9)'s mean gap
(meanMargin). Supplied step: none; both score windows are derived. Conclusion: on the product
of the two corridor events, of probability at least 1-(eps_C+eps_I), every congruent correct
latency is shorter than every incongruent one; and the mean correct latency is shorter in the
congruent case. -/
@[clause "02.18" 2]
theorem result_02_18_clause_2 (CC CI : AdmittedFrozen Ω N n T Λ J) (iC iI : Fin N)
    (WC : FanTargetWindow CC.run 0 iC) (WI : FanTargetWindow CI.run 0 iI)
    (separation : WC.d + max WC.rplus
        (passageTime CC.run.data.toPhysicalBrownianData.data.activity.ν
        WC.target WC.start WC.bplus) <
      WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalBrownianData.data.activity.ν
        WI.target WI.start WI.bminus))
    (correctC correctI : Set Ω) (hcC : MeasurableSet correctC) (hcI : MeasurableSet correctI)
    (hpC : 0 < CC.run.data.μ.real correctC) (hpI : 0 < CI.run.data.μ.real correctI)
    (scoredC : CC.run.act 0 iC
      (WC.d + max WC.rminus (passageTime CC.run.data.toPhysicalBrownianData.data.activity.ν
        WC.target WC.start WC.bminus))
      (WC.d + max WC.rplus (passageTime CC.run.data.toPhysicalBrownianData.data.activity.ν
        WC.target WC.start WC.bplus)) ⊆ correctC)
    (scoredI : CI.run.act 0 iI
      (WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalBrownianData.data.activity.ν
        WI.target WI.start WI.bminus))
      (WI.d + max WI.rplus (passageTime CI.run.data.toPhysicalBrownianData.data.activity.ν
        WI.target WI.start WI.bplus)) ⊆ correctI)
    (tailC : MemLp (CC.run.latency 0) 2 (cond CC.run.data.μ correctC))
    (tailI : MemLp (CI.run.latency 0) 2 (cond CI.run.data.μ correctI))
    {MC MI : ℝ} (hMC : 0 ≤ MC) (hMI : 0 ≤ MI)
    (momentC : (∫ z, CC.run.latency 0 z ^ 2 ∂(cond CC.run.data.μ correctC)) ≤ MC ^ 2)
    (momentI : (∫ z, CI.run.latency 0 z ^ 2 ∂(cond CI.run.data.μ correctI)) ≤ MI ^ 2)
    (meanMargin : WC.d + max WC.rplus
        (passageTime CC.run.data.toPhysicalBrownianData.data.activity.ν
        WC.target WC.start WC.bplus) + MC * Real.sqrt CC.run.control.failure <
      (WI.d + max WI.rminus (passageTime CI.run.data.toPhysicalBrownianData.data.activity.ν
        WI.target WI.start WI.bminus)) * (1 - CI.run.control.failure)) :
    1 - (CC.run.control.failure + CI.run.control.failure) ≤
      (CC.run.data.μ.prod CI.run.data.μ).real
        {z | CC.run.latency 0 z.1 < CI.run.latency 0 z.2} ∧
    (∫ z, CC.run.latency 0 z ∂(cond CC.run.data.μ correctC)) <
      ∫ z, CI.run.latency 0 z ∂(cond CI.run.data.μ correctI) :=
  result_02_18_clause_2_general CC.toNoise CI.toNoise iC iI WC WI separation correctC correctI hcC
    hcI hpC hpI scoredC scoredI tailC tailI hMC hMI momentC momentI meanMargin


/-- 02.16 clause 3; ORDER O09 (repairs O06). Admission-and-adapter: C, an admitted frozen
application whose run holds the preceding interval and the light.
Own conditions, the fields of the press test on that run:
the baseline and light press routes (`base`, `press`, possibly one content); the preceding
interval's presses from its first native slot k0, certified by the baseline route's own V
margins (a first-press fan window from the interval's onset d: the route's held comparison and
read, rivals below, the remaining native pause at d inside its bounds and below one action pause;
the base read at or above the bar plus the score error from the earliest first press plus one
pause through the latest (B+1)-th press; every other output below the bar minus the error from d
through that time; the latest (B+1)-th press before the light onset a and the earliest next
release at or after a); the light of duration D≥0 with a+D within the horizon; the light's press
count n with its certificate at the next native slot: n=0 when neither press route's reference
read reaches the bar minus the score error during [a,a+D], or n=m+1 by a first-press fan window
from a (the press route's held comparison with its aversive read, e.g. O=x−a_v v, rivals below,
and the remaining native pause r at light onset inside its bounds), the press read at or above
the bar plus the error from the earliest first press plus one pause through the latest (m+1)-th
press, every other output, the baseline route included, below the bar minus the error from a
through that time, the latest (m+1)-th press within the light and the earliest next release after
it; the trials with some press in [d,a)∪[a,a+D] measurable and of positive mass; the ratio
integrable on them.
Supplied step: none; both interval counts are derived from the actual native records,
the light's first press after the remaining pause left by the last baseline press. Conclusion:
on the corridor event the light holds exactly n presses and the preceding interval exactly B+1,
and the conditional mean suppression ratio n_light/(n_light+n_pre) over the defined trials lies
within eps of n/(n+B+1). No no-press trial is zero-filled. No worked compatible case: the built
cases have one content and no press routes. -/
@[clause "02.16" 3]
theorem result_02_16_clause_3 (C : AdmittedFrozen Ω N n T Λ J) (P : PressTest C.run) :
    let ratio := (P.lightCount : ℝ) / ((P.lightCount : ℝ) + ((P.baseCount + 1 : ℕ) : ℝ))
    (∀ z ∈ C.run.good, C.run.pressesIn P.base P.press (Icc P.a (P.a + P.D)) z = P.lightCount ∧
      C.run.pressesIn P.base P.press (Ico P.baseline.first.d P.a) z = P.baseCount + 1) ∧
    ratio - C.run.control.failure ≤
      ∫ z, C.run.suppressionRatio P.base P.press P.baseline.first.d P.a P.D z
        ∂(cond C.run.data.μ (pressDefined C.run P.base P.press P.baseline.first.d P.a P.D)) ∧
    (∫ z, C.run.suppressionRatio P.base P.press P.baseline.first.d P.a P.D z
        ∂(cond C.run.data.μ (pressDefined C.run P.base P.press P.baseline.first.d P.a P.D))) ≤
      ratio + C.run.control.failure :=
  result_02_16_clause_3_general C.toNoise P

/-- 02.16 clause 3, order; ORDER O09 (repairs O06). Admission-and-adapter: CC, CS, the admitted
frozen applications of the compound and the single press case, each run holding the preceding
interval and the light. Own conditions: each case's press test as in result_02_16_clause_3
(compound, single), either light count possibly zero; both failure bounds below one
(compoundFailure, singleFailure); and (16.5)'s strict ratio gap n_C/(n_C+B_C)−n_S/(n_S+B_S) >
eps_S/(1−eps_S)+eps_C/(1−eps_C) on the certified counts, B the preceding interval's
(sourceRatioMargin). Supplied step: none; every count is derived. Conclusion: the conditional
mean suppression ratio after compound training exceeds that after single-cue training, so
compound training leaves less suppression. No worked compatible case: the built cases have one
content and no press routes. -/
@[clause "02.16" 3]
theorem result_02_16_clause_3_order (CC CS : AdmittedFrozen Ω N n T Λ J)
    (compound : PressTest CC.run) (single : PressTest CS.run)
    (compoundFailure : CC.run.control.failure < 1) (singleFailure : CS.run.control.failure < 1)
    (sourceRatioMargin : CS.run.control.failure / (1 - CS.run.control.failure) +
      CC.run.control.failure / (1 - CC.run.control.failure) <
        (compound.lightCount : ℝ) / ((compound.lightCount : ℝ) +
          ((compound.baseCount + 1 : ℕ) : ℝ)) -
        (single.lightCount : ℝ) / ((single.lightCount : ℝ) + ((single.baseCount + 1 : ℕ) : ℝ))) :
    (∫ z, CS.run.suppressionRatio single.base single.press single.baseline.first.d single.a
        single.D z ∂(cond CS.run.data.μ (pressDefined CS.run single.base single.press
          single.baseline.first.d single.a single.D))) <
      ∫ z, CC.run.suppressionRatio compound.base compound.press compound.baseline.first.d
        compound.a compound.D z ∂(cond CC.run.data.μ (pressDefined CC.run compound.base
          compound.press compound.baseline.first.d compound.a compound.D)) :=
  result_02_16_clause_3_order_general CC.toNoise CS.toNoise compound single compoundFailure
    singleFailure sourceRatioMargin


/-- 02.17 clause 1; ORDER O09 (repairs O06). Admission-and-adapter: CS, CL, admitted frozen
applications with a short and a long stimulus onset interval. Own conditions: in each a
second-response window W (R1's first-action fan window; R2's onset s and held comparison from
s with constant target and start, a read strictly increasing with read(b-+)=bar-+E; R2's
reference score below the bar minus the error from R1's earliest release to its onset; every
other output, R1 included, below that bar from R1's earliest release through U2, the Claim's
task-completion feedback); (17.1)'s disjoint bounds, the long interval's upper RT2 bound below
the short interval's lower one (separation); the event that the second action occurs (occurS,
occurL, defined as the presence of the second native action, measurable and of positive mass);
(13.9) on the scored population: the second-response time measured from its own onset,
RT2=t2-s, square integrable with conditional second moment E[RT2^2]≤M^2 in each population, the
short interval's scored response following its onset (RT2≥0 almost surely, the reaction time
whose lower mean bound (13.9) states), and (13.9)'s mean gap (u_L-s_L)+M_L√eps_L <
(l_S-s_S)(1-eps_S), with [l,u] the derived window (meanMargin). Supplied step: none; R2's score
window and its release window are derived. Conclusion: on the product of the corridor events,
of probability at least 1-(eps_S+eps_L), the second response measured from its own onset is
slower at the short interval; and the mean second-response time from onset, over trials whose
second action occurs, is larger at the short interval. No absent response is scored. -/
@[clause "02.17" 1]
theorem result_02_17_clause_1 (CS CL : AdmittedFrozen Ω N n T Λ J) (i j : Fin N)
    (WS : SecondResponseWindow CS.run i j) (WL : SecondResponseWindow CL.run i j)
    (separation : max (WL.onset + passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bplus) (WL.first.toLiveFanWindow.upper + CL.run.data.pause false) -
        WL.onset <
      max (WS.onset + passageTime CS.run.data.toPhysicalBrownianData.data.activity.ν
        WS.target WS.start WS.bminus) (WS.first.toLiveFanWindow.lower + CS.run.data.pause false) -
        WS.onset)
    (occurS occurL : Set Ω)
    (hoccurS : occurS =
      {z | (CS.run.data.toPhysicalBrownianData.globalData z).event false 1 ≠ none})
    (hoccurL : occurL =
      {z | (CL.run.data.toPhysicalBrownianData.globalData z).event false 1 ≠ none})
    (hmS : MeasurableSet occurS) (hmL : MeasurableSet occurL)
    (hpS : 0 < CS.run.data.μ.real occurS) (hpL : 0 < CL.run.data.μ.real occurL)
    (tailS : MemLp (fun z ↦ CS.run.latency 1 z - WS.onset) 2 (cond CS.run.data.μ occurS))
    (tailL : MemLp (fun z ↦ CL.run.latency 1 z - WL.onset) 2 (cond CL.run.data.μ occurL))
    {MS ML : ℝ} (hMS : 0 ≤ MS) (hML : 0 ≤ ML)
    (momentS : (∫ z, (CS.run.latency 1 z - WS.onset) ^ 2 ∂(cond CS.run.data.μ occurS)) ≤ MS ^ 2)
    (momentL : (∫ z, (CL.run.latency 1 z - WL.onset) ^ 2 ∂(cond CL.run.data.μ occurL)) ≤ ML ^ 2)
    (scoredAfterOnset : ∀ᵐ z ∂(cond CS.run.data.μ occurS), WS.onset ≤ CS.run.latency 1 z)
    (meanMargin : (max (WL.onset + passageTime CL.run.data.toPhysicalBrownianData.data.activity.ν
        WL.target WL.start WL.bplus) (WL.first.toLiveFanWindow.upper + CL.run.data.pause false) -
        WL.onset) + ML * Real.sqrt CL.run.control.failure <
      (max (WS.onset + passageTime CS.run.data.toPhysicalBrownianData.data.activity.ν
        WS.target WS.start WS.bminus) (WS.first.toLiveFanWindow.lower + CS.run.data.pause false) -
        WS.onset) * (1 - CS.run.control.failure)) :
    1 - (CS.run.control.failure + CL.run.control.failure) ≤
      (CS.run.data.μ.prod CL.run.data.μ).real
        {z | CL.run.latency 1 z.2 - WL.onset < CS.run.latency 1 z.1 - WS.onset} ∧
    (∫ z, (CL.run.latency 1 z - WL.onset) ∂(cond CL.run.data.μ occurL)) <
      ∫ z, (CS.run.latency 1 z - WS.onset) ∂(cond CS.run.data.μ occurS) :=
  result_02_17_clause_1_general CS.toNoise CL.toNoise i j WS WL separation occurS occurL hoccurS
    hoccurL hmS hmL hpS hpL tailS tailL hMS hML momentS momentL scoredAfterOnset meanMargin

/-- 02.16 clause 1; ORDER O04, conditional by O06. Admission-and-adapter: E (eta_b, tau) and the
admitted frozen runs of a compound and a single press case. Own conditions: clause 2's
learning premises; each press case's race as in clause 3, with otherwise the same source
parameters; positive press sensitivity a_v and reachable effective thresholds; (16.5)'s ratio
gap (sourceRatioMargin). Supplied steps: hvC and hvS, the identification of each test's light
aversion with the trained value pL z_Q(T) of (16.2); the training run that would derive it
from initially unlearned aversion with (16.4)'s actual-run error, carried into the test run's
start, is not built. Conclusion: given those identifications, the companion leaves the light
less aversive (v_C<v_S), the compound case's press count is at least the single one's, and the
compound case's mean suppression ratio is larger. -/
@[clause "02.16" 1 if hvC hvS]
theorem result_02_16_clause_1 (E : AdmittedExperiment Ω N n T Λ J) (b : Fin n) (τ : T)
    (compound single : AdmittedPressRace (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J))
    {pL q QS Tt : ℝ} (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS) (hT : 0 ≤ Tt)
    {h R : ℝ → ℝ} (hh : Continuous h) (hR : IntervalIntegrable R volume 0 Tt)
    (hRnn : ∀ s, 0 ≤ R s) (hhnn : ∀ s, 0 ≤ h s)
    {m : ℕ} (a len hj Rj Bminus Bplus : Fin m → ℝ) (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ a j ∧ a j + len j ≤ Tt)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Icc (a j) (a j + len j)) (Icc (a k) (a k + len k)))
    (hoff : ∀ s ∈ Icc 0 Tt, (∀ j, s ∉ Icc (a j) (a j + len j)) → R s = 0)
    (hbounds : ∀ j, ∀ s ∈ Icc (a j) (a j + len j), hj j ≤ h s ∧ Rj j ≤ R s ∧
      Bminus j ≤ shockFeedback (E.data.data.τ τ) h Tt s ∧
        shockFeedback (E.data.data.τ τ) h Tt s ≤ Bplus j)
    (hhj : ∀ j, 0 < hj j) (hRj : ∀ j, 0 < Rj j) (hB : ∀ j, 0 < Bminus j) (hm : 0 < m)
    (hvC : compound.v = pL * learnedFactor (E.data.data.η b) (E.data.data.τ τ) h R Tt
      (QS + q ^ 2))
    (hvS : single.v = pL * learnedFactor (E.data.data.η b) (E.data.data.τ τ) h R Tt QS)
    (hD : compound.D = single.D) (hr : compound.r = single.r) (hν : compound.ν = single.ν)
    (htarget : compound.target = single.target) (hstart : compound.start = single.start)
    (hω : compound.ω = single.ω) (hav : compound.av = single.av)
    (hθ : compound.C.run.data.pause false = single.C.run.data.pause false)
    (hνpos : 0 < single.ν) (havpos : 0 < single.av)
    (hreach : single.start < single.ω + single.av * compound.v)
    (hhead : single.ω + single.av * single.v < single.target)
    (sourceRatioMargin : single.C.run.control.failure / (1 - single.C.run.control.failure) +
      compound.C.run.control.failure / (1 - compound.C.run.control.failure) <
        ((compound.testCount + 1 : ℕ) : ℝ) / (((compound.testCount + 1 : ℕ) : ℝ) +
          ((compound.baseCount + 1 : ℕ) : ℝ)) -
        ((single.testCount + 1 : ℕ) : ℝ) / (((single.testCount + 1 : ℕ) : ℝ) +
          ((single.baseCount + 1 : ℕ) : ℝ))) :
    compound.v < single.v ∧ single.testCount ≤ compound.testCount ∧
    (∫ z, single.C.run.pressRatio single.baselineRun.run single.press z
        ∂(cond single.C.run.data.μ single.defined)) <
      ∫ z, compound.C.run.pressRatio compound.baselineRun.run compound.press z
        ∂(cond compound.C.run.data.μ compound.defined) :=
  result_02_16_clause_1_general E.toNoise b τ compound.toNoise single.toNoise hpL hq hQS hT hh hR
    hRnn hhnn a len
    hj Rj Bminus Bplus hlen hin hdisj hoff hbounds hhj hRj hB hm hvC hvS hD hr hν htarget hstart
    hω hav hθ hνpos havpos hreach hhead sourceRatioMargin


/-- 02.16, mechanism; ORDER O04, retagged to the entry by O06. Admission-and-adapter: E (its eta_b
at the aversive element b and horizon tau). Own conditions: none beyond the quantified ones.
Supplied step: none. Conclusion: (16.1): at any state whose presences are separable as gamma_j
h with presence rates gamma_j h', whose values at element b and horizon tau are gamma_j z,
with delivery R and the response linear at element b at the evaluated surprise, III's
systematic change of content i's value there is gamma_i eta_b h{R+Q(h'-h/tau)z} with Q=sum_j
gamma_j^2; and (16.2) solves it: for a differentiable profile h and a delivery R integrable on
[0,Tt], at every T in (0,Tt) where R is continuous the learned factor z_Q(T) has derivative
eta_b h(T){R(T)+Q(h'(T)-h(T)/tau)z_Q(T)}. It is a result of the entry, not clause 1 in full. -/
@[clause "02.16"]
theorem result_02_16_clause_1_mechanism (E : AdmittedExperiment Ω N n T Λ J) (b : Fin n)
    (τ : T) :
    let d := E.data.toPhysicalBrownianData.data
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (γ : Fin N → ℝ) (hv hd z R : ℝ),
      (∀ j, d.presence (mindTrace s j) = γ j * hv) →
      (∀ j, assembledPresenceRate d s j = γ j * hd) →
      (∀ j, mindValue s j b τ = γ j * z) → d.reward u b = R →
      d.response (assembledResidual d u s τ) b = assembledResidual d u s τ b → ∀ i,
        assembledDrift d u q s (.inr (.inr (.inl (i, b, τ)))) =
          γ i * (d.η b * hv * (R + (∑ j, γ j ^ 2) * (hd - hv / d.τ τ) * z))) ∧
    (∀ (Q Tt T : ℝ) (h h' R : ℝ → ℝ), (∀ t, HasDerivAt h (h' t) t) →
      IntervalIntegrable R volume 0 Tt → T ∈ Ioo 0 Tt → ContinuousAt R T →
      HasDerivAt (fun t ↦ learnedFactor (d.η b) (d.τ τ) h R t Q)
        (d.η b * h T * (R T + Q * (h' T - h T / d.τ τ) *
          learnedFactor (d.η b) (d.τ τ) h R T Q)) T) :=
  result_02_16_clause_1_mechanism_general E.toNoise b τ


/-- 02.9 clause 6; ORDER O04. Admission-and-adapter: E. Own conditions: none. Supplied step: none.
Conclusion: (i) at every admissible argument whose values are all zero, each content's value
innovation loading at each horizon is a nonzero matrix (C2 through admission), so innovation
remains at zero value; (ii) on the constructed run each value coordinate is its start plus the
integral of III's systematic drift plus its own innovation, a separate additive term that the
drift's rank bound does not touch; (iii) the innovation need not have rank one: the built two-
content, two-element instance rankTwoInstance is admitted, and against one source increment
its content-by-element value innovation is the identity, of rank two. -/
@[clause "02.9" 6]
theorem result_02_9_clause_6 (E : AdmittedExperiment Ω N n T Λ J) :
    (∀ x ∈ (instanceArgumentDomain : Set (InstanceArguments N n T Λ)),
      (∀ i b a, mindValue x.1 i b a = 0) → ∀ i a,
        (fun b j ↦ E.mind.amplitude x (.inr (.inr (.inl (i, b, a)))) j) ≠ 0) ∧
    (∀ (z : Ω) (t : ℝ), 0 ≤ t → ∀ i b a,
      mindValue ((E.data.toPhysicalBrownianData.globalData z).state t) i b a =
        mindValue ((E.data.toPhysicalBrownianData.globalData z).state 0) i b a +
        (∫ s in (0 : ℝ)..t, assembledDrift (E.data.toPhysicalBrownianData.globalData z).data
          ((E.data.toPhysicalBrownianData.globalData z).input s)
          ((E.data.toPhysicalBrownianData.globalData z).pulse s)
          ((E.data.toPhysicalBrownianData.globalData z).state s) (.inr (.inr (.inl (i, b, a))))) +
        (E.data.toPhysicalBrownianData.globalData z).driver t.toNNReal
          (.inr (.inr (.inl (i, b, a))))) ∧
    InstanceAdmission rankTwoInstance ∧
    (Matrix.of fun (i : Fin 2) (b : Fin 2) ↦ ∑ j, rankTwoInstance.amplitude 0
      (.inr (.inr (.inl (i, b, ())))) j *
        (if j = .inr (.inr (.inl (0, 0, ()))) ∨ j = .inr (.inr (.inl (1, 1, ()))) then 1 else 0)
      ).rank = 2 :=
  result_02_9_clause_6_general E.toNoise


/-- 02.1 clause 3; ORDER O04. Admission-and-adapter: E. Own conditions: a realization z. Supplied
step: none. Conclusion, on the constructed run: (i) every recorded focus is of a content in
the aware set (activity at or above the awareness bar) with its attention read at its bar, and
every recorded action is of an output in C_out with its output read at the action bar; (ii) on
every finite horizon the attention pulse is binary and is the half-open pulse of the run's own
focus record; (iii) each clock's next release is its last event plus its pause; (iv) so the
physical state alone need not determine the evolution: in the admitted base instance, at one
physical state with one input, the activity drift under the pulse of a record with a focus at
that time differs from the drift under the empty record's pulse. This is the history
dependence the Claim's 'need not be Markov' rests on; a statement about the conditional law of
the state process is not made. -/
@[clause "02.1" 3]
theorem result_02_1_clause_3 (E : AdmittedExperiment Ω N n T Λ J) (z : Ω) :
    let G := E.data.toPhysicalBrownianData.globalData z
    (∀ j t i, G.event true j = some (t, i) →
      G.reads.awarenessBar ≤ mindActivity (G.state t) i ∧
        G.reads.attentionBar ≤ G.reads.attention (physicalReadState i (G.realPath t))) ∧
    (∀ j t i, G.event false j = some (t, i) →
      G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) ∧
    (∀ (H : ℝ≥0) (t : ℝ), t ∈ Icc 0 (H : ℝ) → ∀ i, G.pulse t i ∈ ({0, 1} : Set ℝ) ∧
      G.pulse t i = historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t i) ∧
    (∀ (H : ℝ) (c : Bool) (k : ℕ) (t : ℝ) (i : Fin N),
      ((G.native H c).search k).event = some (t, i) →
        (G.native H c).release (k + 1) = t + G.pause c) ∧
    InstanceAdmission (baseInstance 1) ∧
    assembledDrift (baseInstance 1).drift 0
        (fun _ ↦ historyPulse ((baseInstance 1).pause true) (oneFocusHistory 0 (0 : Fin 1)) 0 0) 0
        (.inr (.inl 0)) ≠
      assembledDrift (baseInstance 1).drift 0
        (fun _ ↦ historyPulse ((baseInstance 1).pause true) (emptyHistory (Fin 1)) 0 0) 0
        (.inr (.inl 0)) :=
  result_02_1_clause_3_general E.toNoise z


/-- 02.20 clause 5 (RP15, arrival bracket); ORDER O06. Admission-and-adapter: C. Own conditions:
none beyond the quantified ones. Supplied step: none. Conclusion: the corridor event has
probability at least 1-eps, and on it, for every scalar read f of the full state whose
oscillation over the state error E is at most eps_S (any continuous read with its uniform
error), and for each native output and attention score with its computed error, the read's
first hit of a level theta in [0,H] lies between the reference's first hits of theta-eps_S and
theta+eps_S. Hitting times are censored to [0,H] and are infinity when there is no hit: no
actual hit forces no raised reference hit, and an actual hit forces a lowered reference hit no
later. -/
@[clause "02.20" 5]
theorem result_02_20_clause_5_bracket (C : AdmittedFrozen Ω N n T Λ J) :
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧ ∀ z ∈ C.run.good,
    (∀ (f : MindState (Fin N) n T Λ → ℝ) (εS ϑ : ℝ),
      (∀ x y : MindState (Fin N) n T Λ, ‖x - y‖ ≤ C.run.control.error → |f x - f y| ≤ εS) →
      firstHit C.run.horizon (fun t ↦ ϑ - εS ≤
          f (C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t)) ≤
        firstHit C.run.horizon
          (fun t ↦ ϑ ≤ f ((C.run.data.toPhysicalBrownianData.globalData z).state t)) ∧
      firstHit C.run.horizon
          (fun t ↦ ϑ ≤ f ((C.run.data.toPhysicalBrownianData.globalData z).state t)) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + εS ≤
          f (C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t))) ∧
    (∀ (i : Fin N) (ϑ : ℝ),
      firstHit C.run.horizon (fun t ↦ ϑ - C.run.error ≤ C.run.score i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.output z i t) ∧
      firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.output z i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + C.run.error ≤ C.run.score i t)) ∧
    (∀ (i : Fin N) (ϑ : ℝ),
      firstHit C.run.horizon (fun t ↦ ϑ - C.run.control.scoreError C.run.data.reads.attention
          C.experiment.admission.attention_lipschitz ≤
          frozenScoreReference C.run.reference C.run.data.reads.attention i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.attention z i t) ∧
      firstHit C.run.horizon (fun t ↦ ϑ ≤
          frozenScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.attention z i t) ≤
        firstHit C.run.horizon (fun t ↦ ϑ + C.run.control.scoreError C.run.data.reads.attention
          C.experiment.admission.attention_lipschitz ≤
          frozenScoreReference C.run.reference C.run.data.reads.attention i t)) :=
  result_02_20_clause_5_bracket_general C.toNoise


/-- 02.18 clause 3, live visibility; ORDER O06. Admission-and-adapter: C, an admitted frozen
application for one light trial. Own conditions: the light content; its gain a>0, the other
loads plus floor K>0, intensity I>=0 and exposure d in (0,H]; the reference light activity
from rest, its complete target [aI/(K+aI)-g]_+ during exposure (the local light-input code)
and at most the reference peak after offset; the band 0<E<alpha for the state error E, and
g+(alpha+E)/F<1 for F=1-exp(-nu d). Supplied step: none. Conclusion, with I_minus and I_plus
the boundary intensities (18.3) at alpha-E and alpha+E: below I_minus the light reaches
awareness during the observation window [0,H] with probability at most eps; at or above I_plus
it is at awareness by offset with probability at least 1-eps; so every detection criterion
strictly between eps and 1-eps is met only at intensities in [I_minus, I_plus). The
(18.4)-(18.5) energy bounds at alpha-E and alpha+E are result_02_18_clause_3 at those levels. -/
@[clause "02.18" 3]
theorem result_02_18_clause_3_live (C : AdmittedFrozen Ω N n T Λ J) (light : Fin N)
    {a K I d : ℝ} (ha : 0 < a) (hK : 0 < K) (hI : 0 ≤ I) (hd : 0 < d)
    (hdH : d ≤ C.run.horizon) (hrest : C.run.refAct light 0 = 0)
    (hexposure : ∀ s ∈ Ioc 0 d, C.run.reference.target light s =
      max (a * I / (K + a * I) - C.run.data.toPhysicalBrownianData.data.activity.g) 0)
    (hoffset : ∀ s ∈ Ioc d (C.run.horizon : ℝ), C.run.reference.target light s ≤
      max (a * I / (K + a * I) - C.run.data.toPhysicalBrownianData.data.activity.g) 0 *
        (1 - Real.exp (-C.run.data.toPhysicalBrownianData.data.activity.ν * d)))
    (hband : C.run.control.error < C.run.data.reads.awarenessBar)
    (hrange : C.run.data.toPhysicalBrownianData.data.activity.g +
      (C.run.data.reads.awarenessBar + C.run.control.error) /
        (1 - Real.exp (-C.run.data.toPhysicalBrownianData.data.activity.ν * d)) < 1) :
    let ν := C.run.data.toPhysicalBrownianData.data.activity.ν
    let g := C.run.data.toPhysicalBrownianData.data.activity.g
    let α := C.run.data.reads.awarenessBar
    let E := C.run.control.error
    let F := 1 - Real.exp (-ν * d)
    let Iminus := K / a * (g + (α - E) / F) / (1 - g - (α - E) / F)
    let Iplus := K / a * (g + (α + E) / F) / (1 - g - (α + E) / F)
    let seen := {z | ∃ t ∈ Icc 0 (C.run.horizon : ℝ),
      α ≤ (C.run.data.toPhysicalBrownianData.globalData z).state t (.inr (.inl light))}
    (I < Iminus → C.run.data.μ.real seen ≤ C.run.control.failure) ∧
    (Iplus ≤ I → 1 - C.run.control.failure ≤ C.run.data.μ.real
      {z | α ≤ (C.run.data.toPhysicalBrownianData.globalData z).state d (.inr (.inl light))}) ∧
    (Iplus ≤ I → 1 - C.run.control.failure ≤ C.run.data.μ.real seen) ∧
    (∀ q, C.run.control.failure < q → q < 1 - C.run.control.failure →
      (q ≤ C.run.data.μ.real seen → Iminus ≤ I) ∧ (C.run.data.μ.real seen ≤ q → I < Iplus)) :=
  result_02_18_clause_3_live_general C.toNoise light ha hK hI hd hdH hrest hexposure hoffset hband
    hrange


/-- 02.20 clause 4 (RP12), continuing-learning references; ORDER O06. Admission-and-adapter:
C, an admitted application whose reference keeps learning (the learning corridor). Own
conditions: a family F_k of signed quantities of the state path, the attention score paths and
the output score paths; verified sensitivities LS_k, LY_k, LO_k in the uniform norms on [0,H]
(sensitivity); and, for every draw z, the margin F_k(reference of z)>LS_k E+LY_k E_Y+LO_k E_O
with the learning corridor's computed state and score errors (margin). Supplied step: none.
Conclusion: with probability at least 1-eps every F_k is positive on the actual run at once,
on the one learning-corridor event; no further union bound is spent. -/
@[clause "02.20" 4]
theorem result_02_20_clause_4_learning (C : AdmittedLearning Ω N n T Λ J) {ι : Type*}
    (F : ι → (ℝ → MindState (Fin N) n T Λ) → (Fin N → ℝ → ℝ) → (Fin N → ℝ → ℝ) → ℝ)
    (LS LY LO : ι → ℝ)
    (sensitivity : ∀ k x x' Y Y' O O' (eS eY eO : ℝ),
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ j, |x t j - x' t j| ≤ eS) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |Y i t - Y' i t| ≤ eY) →
      (∀ t ∈ Icc 0 (C.run.horizon : ℝ), ∀ i, |O i t - O' i t| ≤ eO) →
      |F k x Y O - F k x' Y' O'| ≤ LS k * eS + LY k * eY + LO k * eO)
    (margin : ∀ z k, LS k * C.run.control.error + LY k * C.run.control.scoreError
        C.run.data.reads.attention C.experiment.admission.attention_lipschitz +
        LO k * C.run.control.scoreError C.run.data.reads.output C.run.output_regular <
      F k (fun t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t)
        (learningScoreReference C.run.reference C.run.data.reads.attention z)
        (learningScoreReference C.run.reference C.run.data.reads.output z)) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ k,
      0 < F k (fun t ↦ (C.run.data.toPhysicalBrownianData.globalData z).state t)
        (learningScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.attention z)
        (learningScoreActual C.run.data.toPhysicalBrownianData C.run.data.reads.output z)} :=
  result_02_20_clause_4_learning_general C.toNoise F LS LY LO sensitivity margin

end
end MindFormal

namespace MindFormal
noncomputable section
set_option linter.style.longLine false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- 02.15; ORDER L38; clauses 4. P: Ω, N, n, T, Λ, J, their displayed measurable/finiteness instances and E (the existing admitted experiment, ground and native construction). E: Ht, B, hHt, i, j, l, H, hR, A, a, d, e0, dT, er0, ac, R, m, D0, wp, p, Estar, hH, hhR, hrec, hA, ha, hd, hend, hlam, hac, hm, hβ, hβ1, hwp, hstart, htraceStart, hinit, htarget, hgain, hpresence, hRcap, hW, hP, hError. The actual activities satisfy the L1 bound L, D4 gives the trace error, both products satisfy Q, and full II gives DW and its surviving recall gap; the common own-noise event has mass at least 1 minus the computed box bill. No supplied step. Full parameter readings and scope: Chapters/L38.md. -/
@[clause "02.15" 4]
theorem result_02_15_clause_4_own
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J)
    {Ht : ℝ≥0} (B : OwnBox E Ht) (hHt : Ht ≤ E.horizon)
    (i j : Fin N) (l : Λ) {H hR A a d e0 dT er0 ac R m D0 wp p Estar : ℝ}
    (hH : 0 ≤ H) (hhR : 0 ≤ hR) (hrec : H+hR ≤ Ht)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d) (hend : a+2*d ≤ H)
    (hlam : 0 < E.mind.drift.rate l) (hac : 0 ≤ ac) (hm : 0 < m)
    (hβ : 0 < E.mind.drift.β) (hβ1 : E.mind.drift.β < 1) (hwp : 0 ≤ wp)
    (hstart : ∀ ω ∈ B.stream, ∀ b : Bool,
      |mindActivity (E.start.state ω).val (if b then j else i)| ≤ e0)
    (htraceStart : ∀ ω ∈ B.stream, ∀ b : Bool,
      |mindTrace (E.start.state ω).val (if b then j else i) l| ≤ er0)
    (hinit : ∀ ω ∈ B.stream, -D0 ≤
      mindRelation (E.start.state ω).val j i-mindRelation (E.start.state ω).val i j)
    (htarget : ∀ ω ∈ B.stream, ∀ t ∈ Icc 0 H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) →
      ∀ b : Bool, |(E.supportHistory ω).target (if b then j else i) t-
        studyPulse A (if b then a+d else a) d t| ≤ dT)
    (hgain : ∀ δ, E.mind.drift.gain δ = m)
    (hpresence : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      E.mind.drift.presence (mindTrace s (if b then j else i)) =
        ac*mindTrace s (if b then j else i) l)
    (hRcap : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |mindTrace s (if b then j else i) l| ≤ R)
    (hW : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |mindRelation s (if b then i else j) (if b then j else i)| ≤ wp)
    (hP : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |E.mind.drift.presence (mindTrace s (if b then j else i))| ≤ p)
    (hError : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ u q : Fin N → ℝ,
      0 ≤ u → u ∈ B.inputs → (∀ k, q k ∈ ({0,1} : Set ℝ)) → ∀ b : Bool,
      |E.mind.drift.drive (u (if b then j else i)) (q (if b then j else i))
          (mindValue s (if b then j else i))-
        ∑ k, mindRelation s (if b then j else i) k*mindActivity s k| ≤ Estar) :
    let L := studyL A E.mind.activity.ν H dT B.ϖx e0
    let Q := studyQ ac R L A d er0 (E.mind.drift.rate l)
    let DW := studyDW m E.mind.drift.β (studyJ ac A (E.mind.drift.rate l) d)
      D0 Q wp A d L p Estar H B.ϖW
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      let G := E.supportHistory ω
      (∀ b : Bool, (∫ t in (0 : ℝ)..H,
        |mindActivity (G.state t) (if b then j else i)-
          studyPulse A (if b then a+d else a) d t|) ≤ L) ∧
      (∀ b : Bool, ∀ t ∈ Icc 0 H,
        |mindTrace (G.state t) (if b then j else i) l-
          pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t| ≤
            er0+G.data.rate l*L) ∧
      (∀ b : Bool,
        |(∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) (if b then i else j)*
            mindTrace (G.state t) (if b then j else i) l)-
          (∫ t in (0 : ℝ)..H, ac*studyPulse A (if b then a else a+d) d t*
            pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t)| ≤ Q) ∧
      DW ≤ mindRelation (G.state H) j i-mindRelation (G.state H) i j ∧
      ∀ t ∈ Icc H (H+hR), DW-2*hR*B.KW-4*B.ϖW ≤
        mindRelation (G.state t) j i-mindRelation (G.state t) i j := by
  exact StateExperiment.study_pair_event
    (E := E) (Ht := Ht) (B := B) (hHt := hHt)
    (i := i) (j := j) (l := l) (H := H)
    (hR := hR) (A := A) (a := a) (d := d)
    (e0 := e0) (dT := dT) (er0 := er0) (ac := ac)
    (R := R) (m := m) (D0 := D0) (wp := wp)
    (p := p) (Estar := Estar) (hH := hH) (hhR := hhR)
    (hrec := hrec) (hA := hA) (ha := ha) (hd := hd)
    (hend := hend) (hlam := hlam) (hac := hac) (hm := hm)
    (hβ := hβ) (hβ1 := hβ1) (hwp := hwp) (hstart := hstart)
    (htraceStart := htraceStart) (hinit := hinit) (htarget := htarget) (hgain := hgain)
    (hpresence := hpresence) (hRcap := hRcap) (hW := hW) (hP := hP)
    (hError := hError)

/-- 02.16; ORDER L38; clauses 1. P: Ω, N, n, T, Λ, J, their displayed measurable/finiteness instances and E (the existing admitted experiment, ground and native construction). E: Ht, B, C, Rread, hHt, press, base, b, a, γ, z, e0, dv, Lv, Ev', H, av, h, h', shock, hH, htrain, hav, he0, hdv, hLv, hh, hh', hshock, hz, hzEq, hstart, hrow, trainingInputs, hTrainingInputs, hdefect, hread, hEv', η, τ, pL, q, QS, hη, hpL, hq, hQS, hmatched, hlight, hQSsum, hQCsum, hshock0, hpresence0, m, shockStart, len, hj, Rj, Bminus, Bplus, hlen, hin, hdisj, hoff, hbounds, hhj, hRj, hBm, valueMargin, d, onset, D, LB, UB, LL, UL, k, mB, mL, hd, hD, htest, hBL, hBU, hclock, hbeforeB, hqualB, hrivalsB, hpersistB, hlastB, hnextB, hquiet, hLL, hclockL, hbeforeL, hqualL, hrivalsL, hpersistL, hlastL, hnextL, hε, ratioMargin. The trained light values are identified by the linear quadrature and Gronwall error, carried into the test on the same continuing run, and give native baseline and light counts and their conditional suppression ordering. No supplied step. Full parameter readings and scope: Chapters/L38.md. -/
@[clause "02.16" 1]
theorem result_02_16_clause_1_continuing
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J]
    (E : Bool → StateExperiment Ω N n T Λ J) (Ht : ℝ≥0)
    (B : ∀ g, OwnBox (E g) Ht) (C : ∀ g, LoadComparison (B g))
    (Rread : ∀ g, OutputComparison (C g)) (hHt : ∀ g, Ht ≤ (E g).horizon)
    (press base : Fin N) (b : Fin n) (a : T)
    (γ : Bool → Fin N → ℝ) (z : Bool → ℝ → ℝ)
    (e0 dv Lv Ev' : Bool → ℝ) {H av : ℝ} {h h' shock : ℝ → ℝ}
    (hH : 0 ≤ H) (htrain : H ≤ Ht) (hav : 0 < av)
    (he0 : ∀ g, 0 ≤ e0 g) (hdv : ∀ g, 0 ≤ dv g) (hLv : ∀ g, 0 ≤ Lv g)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hshock : IntervalIntegrable shock volume 0 H) (hz : ∀ g, Continuous (z g))
    (hzEq : ∀ g, ∀ t ∈ Icc 0 H, z g t = ∫ s in (0 : ℝ)..t,
      (E g).mind.drift.η b*h s*(shock s+(∑ j, γ g j^2)*
        (h' s-h s/(E g).mind.drift.τ a)*z g s))
    (hstart : ∀ g, ∀ ω ∈ (B g).stream, ∀ i,
      |mindValue ((E g).start.state ω).val i b a| ≤ e0 g)
    (hrow : ∀ g, ∀ t ∈ Icc 0 H, ∀ i,
      ∑ j, |(E g).mind.drift.η b*h t*(h' t-h t/(E g).mind.drift.τ a)*γ g i*γ g j| ≤ Lv g)
    (trainingInputs : Bool → ℝ → Set (Fin N → ℝ))
    (hTrainingInputs : ∀ g, ∀ ω ∈ (B g).stream, ∀ hist,
      ChronologicalHistory hist → ∀ t ∈ Icc 0 H,
      strictPastInput (E g).world.world t hist ω ∈ trainingInputs g t)
    (hdefect : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 H, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ trainingInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledDrift (E g).mind.drift u q s (.inr (.inr (.inl (i,b,a))))-
        (E g).mind.drift.η b*h t*γ g i*(shock t+(h' t-h t/(E g).mind.drift.τ a)*
          ∑ j, γ g j*mindValue s j b a)| ≤ dv g)
    (hread : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s.val →
      (E g).mind.reads.output (physicalReadState press s)=
        mindActivity s.val press-av*mindValue s.val press b a)
    (hEv' : ∀ g, companionError (B g) H (e0 g) (dv g) (Lv g)+
      (B g).Kv*((Ht : ℝ)-H)+2*(B g).ϖv ≤ Ev' g)
    {η τ pL q QS : ℝ} (hη : 0 < η) (hpL : 0 < pL) (hq : 0 < q) (hQS : 0 ≤ QS)
    (hmatched : ∀ g, (E g).mind.drift.η b=η ∧ (E g).mind.drift.τ a=τ)
    (hlight : ∀ g, γ g press=pL)
    (hQSsum : ∑ j, γ false j^2=QS) (hQCsum : ∑ j, γ true j^2=QS+q^2)
    (hshock0 : ∀ s, 0 ≤ shock s) (hpresence0 : ∀ s, 0 ≤ h s)
    {m : ℕ} (shockStart len hj Rj Bminus Bplus : Fin m → ℝ)
    (hlen : ∀ j, 0 < len j)
    (hin : ∀ j, 0 ≤ shockStart j ∧ shockStart j+len j ≤ H)
    (hdisj : ∀ j k, j ≠ k → Disjoint
      (Icc (shockStart j) (shockStart j+len j)) (Icc (shockStart k) (shockStart k+len k)))
    (hoff : ∀ s ∈ Icc 0 H, (∀ j, s ∉ Icc (shockStart j) (shockStart j+len j)) → shock s=0)
    (hbounds : ∀ j, ∀ s ∈ Icc (shockStart j) (shockStart j+len j),
      hj j ≤ h s ∧ Rj j ≤ shock s ∧ Bminus j ≤ shockFeedback τ h H s ∧
        shockFeedback τ h H s ≤ Bplus j)
    (hhj : ∀ j, 0 ≤ hj j) (hRj : ∀ j, 0 ≤ Rj j) (hBm : ∀ j, 0 < Bminus j)
    (valueMargin : Ev' false+Ev' true < η*pL*∑ j,
      len j*hj j*Rj j*Real.exp (-η*QS*Bplus j)*(1-Real.exp (-η*q^2*Bminus j)))
    (d onset D : ℝ) (LB UB LL UL : Bool → ℝ) (k : Bool → ℕ) (mB : ℕ) (mL : Bool → Option ℕ)
    (hd : H ≤ d) (hD : 0 ≤ D) (htest : onset+D ≤ Ht)
    (hBL : ∀ g, d ≤ LB g) (hBU : ∀ g, LB g ≤ UB g)
    (hclock : ∀ g, ∀ ω ∈ (B g).stream,
      d ≤ (((E g).supportHistory ω).native Ht false).release (k g) ∧
      (((E g).supportHistory ω).native Ht false).release (k g) ≤ (UB g) ∧
      (((E g).supportHistory ω).native Ht false).release (k g) < d+(E g).mind.pause false)
    (hbeforeB : ∀ g, ∀ t ∈ Ico d (LB g), ∀ i,
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hqualB : ∀ g, 0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
      (companionError (B g) H (e0 g) (dv g) (Lv g)) H (UB g) base)
    (hrivalsB : ∀ g, ∀ t ∈ Icc (LB g) ((UB g)+mB*(E g).mind.pause false), ∀ i, i ≠ base →
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hpersistB : ∀ g, ∀ t ∈ Icc ((LB g)+(E g).mind.pause false) ((UB g)+mB*(E g).mind.pause false),
      0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t base)
    (hlastB : ∀ g, (UB g)+mB*(E g).mind.pause false < onset)
    (hnextB : ∀ g, onset ≤ (LB g)+(mB+1)*(E g).mind.pause false)
    (hquiet : ∀ g, mL g=none → ∀ t ∈ Icc onset (onset+D), ∀ i,
      (i=base ∨ i=press) → trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hLL : ∀ g, mL g ≠ none → onset ≤ (LL g) ∧ (LL g) ≤ (UL g))
    (hclockL : ∀ g, mL g ≠ none → (UB g)+(mB+1)*(E g).mind.pause false ≤ (UL g))
    (hbeforeL : ∀ g, mL g ≠ none → ∀ t ∈ Ico onset (LL g), ∀ i,
      trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hqualL : ∀ g, mL g ≠ none → 0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
      (companionError (B g) H (e0 g) (dv g) (Lv g)) H (UL g) press)
    (hrivalsL : ∀ g m, mL g=some m → ∀ t ∈ Icc (LL g) ((UL g)+m*(E g).mind.pause false), ∀ i,
      i ≠ press → trainedPressUpper (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t i < 0)
    (hpersistL : ∀ g m, mL g=some m →
      ∀ t ∈ Icc ((LL g)+(E g).mind.pause false) ((UL g)+m*(E g).mind.pause false),
      0 ≤ trainedPressLower (Rread g) press av (γ g press*z g H)
        (companionError (B g) H (e0 g) (dv g) (Lv g)) H t press)
    (hlastL : ∀ g m, mL g=some m → (UL g)+m*(E g).mind.pause false ≤ onset+D)
    (hnextL : ∀ g m, mL g=some m → onset+D < (LL g)+(m+1)*(E g).mind.pause false)
    (hε : ∀ g, (B g).errorProbability < 1)
    (ratioMargin :
      (B true).errorProbability/(1-(B true).errorProbability)+
        (B false).errorProbability/(1-(B false).errorProbability) <
      (((mL true).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)/
        ((((mL true).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)+((mB+1 : ℕ) : ℝ))-
      (((mL false).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)/
        ((((mL false).elim 0 (fun m ↦ m+1) : ℕ) : ℝ)+((mB+1 : ℕ) : ℝ))) :
    (η*pL*∑ j, len j*hj j*Rj j*Real.exp (-η*QS*Bplus j)*
      (1-Real.exp (-η*q^2*Bminus j)) ≤ γ false press*z false H-γ true press*z true H) ∧
    (∀ g, z g H=learnedFactor ((E g).mind.drift.η b) ((E g).mind.drift.τ a)
      h shock H (∑ j, γ g j^2)) ∧
    (∃ good : Bool → Set Ω, (∀ g,
      MeasurableSet (good g) ∧ good g ⊆ (B g).stream ∧
      1-(B g).errorProbability ≤ (E g).ground.μ.real (good g) ∧
      ∀ ω ∈ good g,
      (∀ t ∈ Icc 0 H, ∀ i,
        |mindValue (((E g).supportHistory ω).state t) i b a-γ g i*z g t| ≤
          companionError (B g) H (e0 g) (dv g) (Lv g)) ∧
      (∀ t ∈ Icc H (Ht : ℝ), ∀ i,
        |mindValue (((E g).supportHistory ω).state t) i b a-γ g i*z g H| ≤ Ev' g) ∧
      nativePressesIn (((E g).supportHistory ω).native Ht false) base press (Ico d onset)=mB+1 ∧
      nativePressesIn (((E g).supportHistory ω).native Ht false) base press
        (Icc onset (onset+D))=(mL g).elim 0 (fun m ↦ m+1)) ∧
      ∀ ωS ∈ good false, ∀ ωC ∈ good true, ∀ t ∈ Icc H (Ht : ℝ),
        mindValue (((E true).supportHistory ωC).state t) press b a <
          mindValue (((E false).supportHistory ωS).state t) press b a) ∧
    (∫ ω, StateExperiment.nativePressRatio (((E false).supportHistory ω).native Ht false) base press d onset D
      ∂cond (E false).ground.μ {ω | 0 <
        nativePressesIn (((E false).supportHistory ω).native Ht false) base press
          (Icc onset (onset+D))+
        nativePressesIn (((E false).supportHistory ω).native Ht false) base press (Ico d onset)}) <
    ∫ ω, StateExperiment.nativePressRatio (((E true).supportHistory ω).native Ht false) base press d onset D
      ∂cond (E true).ground.μ {ω | 0 <
        nativePressesIn (((E true).supportHistory ω).native Ht false) base press
          (Icc onset (onset+D))+
        nativePressesIn (((E true).supportHistory ω).native Ht false) base press (Ico d onset)} := by
  exact StateExperiment.companion_suppression_on_own_noise
    (E := E) (Ht := Ht) (B := B) (C := C)
    (Rread := Rread) (hHt := hHt) (press := press) (base := base)
    (b := b) (a := a) (γ := γ) (z := z)
    (e0 := e0) (dv := dv) (Lv := Lv) (Ev' := Ev')
    (H := H) (av := av) (h := h) (h' := h')
    (shock := shock) (hH := hH) (htrain := htrain) (hav := hav)
    (he0 := he0) (hdv := hdv) (hLv := hLv) (hh := hh)
    (hh' := hh') (hshock := hshock) (hz := hz) (hzEq := hzEq)
    (hstart := hstart) (hrow := hrow) (trainingInputs := trainingInputs) (hTrainingInputs := hTrainingInputs)
    (hdefect := hdefect) (hread := hread) (hEv' := hEv') (η := η)
    (τ := τ) (pL := pL) (q := q) (QS := QS)
    (hη := hη) (hpL := hpL) (hq := hq) (hQS := hQS)
    (hmatched := hmatched) (hlight := hlight) (hQSsum := hQSsum) (hQCsum := hQCsum)
    (hshock0 := hshock0) (hpresence0 := hpresence0) (m := m) (shockStart := shockStart)
    (len := len) (hj := hj) (Rj := Rj) (Bminus := Bminus)
    (Bplus := Bplus) (hlen := hlen) (hin := hin) (hdisj := hdisj)
    (hoff := hoff) (hbounds := hbounds) (hhj := hhj) (hRj := hRj)
    (hBm := hBm) (valueMargin := valueMargin) (d := d) (onset := onset)
    (D := D) (LB := LB) (UB := UB) (LL := LL)
    (UL := UL) (k := k) (mB := mB) (mL := mL)
    (hd := hd) (hD := hD) (htest := htest) (hBL := hBL)
    (hBU := hBU) (hclock := hclock) (hbeforeB := hbeforeB) (hqualB := hqualB)
    (hrivalsB := hrivalsB) (hpersistB := hpersistB) (hlastB := hlastB) (hnextB := hnextB)
    (hquiet := hquiet) (hLL := hLL) (hclockL := hclockL) (hbeforeL := hbeforeL)
    (hqualL := hqualL) (hrivalsL := hrivalsL) (hpersistL := hpersistL) (hlastL := hlastL)
    (hnextL := hnextL) (hε := hε) (ratioMargin := ratioMargin)

/-- 02.17; ORDER L38; clauses 2. P: Ω, I, N, n, T, Λ, J, their displayed measurable/finiteness instances and E (the existing admitted experiment, ground and native construction). E: Ht, B, C, Q, hHt, later, white, probe, name, yes, no, l, hwp, hyn, A, boost, lag, duration, e0, er0, dT, R, h, rL, rH, fminus, fplus, L, U, NL, NU, AL, AU, d, hR, hh, hend, hfminus, hff, hfR, hparam, hstart, hfocusRead, phaseInputs, hPhaseInputs, htargetU, htargetL, hwhiteBefore, hwhiteQual, hwhiteRivals, hmid, hlater, hkernelLow, hkernelHigh, hsep, hrH, hreportSep, hsupport, hname, hnameBefore, hnameQual, hnameDom, hanswer, hanswerBefore, hanswerQual, hanswerDom, hε. The native white focus window, paused-probe exclusion, later probe focus, K-based trace separation and two native reports hold on one event, giving the stated detection bounds conditional on a correct first name. ProbeKernelPeak proves the single maximum including equal rates. No supplied step. Full parameter readings and scope: Chapters/L38.md. -/
@[clause "02.17" 2]
theorem result_02_17_clause_2_own
    {Ω I : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J]
    (E : I → StateExperiment Ω N n T Λ J)
    (Ht : ℝ≥0) (B : ∀ g, OwnBox (E g) Ht) (C : ∀ g, LoadComparison (B g))
    (Q : ∀ g, OutputComparison (C g)) (hHt : ∀ g, Ht ≤ (E g).horizon)
    (later : I → Bool) (white probe name yes no : Fin N) (l : Λ)
    (hwp : white ≠ probe) (hyn : yes ≠ no)
    (A boost lag duration e0 er0 dT : I → ℝ) (R h rL rH fminus fplus : ℝ)
    (L U NL NU AL AU : I → ℝ) (d : I → ℕ → Fin N → ℝ)
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hend : (Ht : ℝ)=R+h)
    (hfminus : 0 ≤ fminus) (hff : fminus ≤ fplus) (hfR : fplus ≤ R)
    (hparam : ∀ g, 0 ≤ lag g ∧ 0 < duration g ∧ 0 ≤ A g ∧ 0 ≤ boost g ∧
      0 ≤ e0 g ∧ 0 ≤ er0 g ∧ 0 ≤ dT g ∧ 0 < (E g).mind.drift.rate l)
    (hstart : ∀ g, ∀ s0 ∈ (B g).starts,
      mindActivity s0.val probe ≤ e0 g ∧ mindTrace s0.val probe l ≤ er0 g)
    (hfocusRead : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s.val → ∀ i,
      (E g).mind.reads.attention (physicalReadState i s)=mindActivity s.val i)
    (phaseInputs : I → ℝ → Set (Fin N → ℝ))
    (hPhaseInputs : ∀ g, ∀ ω ∈ (B g).stream, ∀ hist,
      ChronologicalHistory hist → ∀ t ∈ Icc 0 R,
      strictPastInput (E g).world.world t hist ω ∈ phaseInputs g t)
    (htargetU : ∀ g, ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → q probe=0 →
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe-studyPulse (A g) (lag g) (duration g) t ≤ dT g)
    (htargetL : ∀ g, later g=true → ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      ∀ t ∈ Icc 0 R, ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ phaseInputs g t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      studyPulse (A g) (lag g) (duration g) t+boost g*q probe-
      normalizedTarget (E g).mind.activity.σ (E g).mind.activity.g
        (assembledInputs (E g).mind.drift u q s) probe ≤ dT g)
    (hwhiteBefore : ∀ g, ∀ t ∈ Ico 0 fminus, ∀ i,
      (C g).reference i t+(C g).activityError i t <
        max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hwhiteQual : ∀ g, max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
      (C g).reference white fplus-(C g).activityError white fplus)
    (hwhiteRivals : ∀ g, ∀ t ∈ Icc fminus fplus, ∀ i, i ≠ white →
      (C g).reference i t+(C g).activityError i t <
        (C g).reference white t-(C g).activityError white t)
    (hmid : ∀ g, later g=false → fplus < lag g ∧
      lag g+duration g < fminus+(E g).mind.pause true ∧
      A g*(1-Real.exp (-(E g).mind.activity.ν*duration g))*
        Real.exp (-(E g).mind.activity.ν*(fminus+(E g).mind.pause true-lag g-duration g))+
        e0 g+dT g+2*(B g).ϖx <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar)
    (hlater : ∀ g, later g=true → fplus+(E g).mind.pause true ≤ L g ∧
      L g ≤ U g ∧ U g ≤ R ∧
      (∀ t ∈ Ico (fminus+(E g).mind.pause true) (L g),
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) t+
          e0 g+dT g+2*(B g).ϖx <
            max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar) ∧
      max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar ≤
        expConv (E g).mind.activity.ν 0 (studyPulse (A g) (lag g) (duration g)) (U g)-
          e0 g-dT g-2*(B g).ϖx ∧
      (∀ t ∈ Icc (fminus+(E g).mind.pause true) (U g), ∀ i, i ≠ probe →
        (C g).reference i t+(C g).activityError i t <
          max (E g).mind.reads.awarenessBar (E g).mind.reads.attentionBar))
    (hkernelLow : ∀ g, later g=false →
      A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        er0 g+e0 g+dT g+2*(B g).ϖx ≤ rL)
    (hkernelHigh : ∀ g, later g=true → ∀ f ∈ Icc (L g) (U g),
      rH ≤ A g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-lag g) (duration g)+
        boost g*probeKernel (E g).mind.activity.ν ((E g).mind.drift.rate l) (R-f)
          ((E g).mind.pause true)-er0 g-e0 g-dT g-2*(B g).ϖx)
    (hsep : rL < rH) (hrH : 0 ≤ rH)
    (hreportSep : ∀ g, rL+(E g).mind.drift.rate l*(B g).X*h <
      rH*Real.exp (-(E g).mind.drift.rate l*h))
    (hsupport : ∀ g, ∀ k < (C g).cells, ∀ t ∈ Ioo ((C g).cut k) ((C g).cut (k+1)),
      ∀ s0 ∈ (B g).starts, ∀ s,
      InCorridorBox s0.val (B g).X (B g).Xr (B g).ρW (B g).ρv s →
      (R ≤ t → if later g then rH*Real.exp (-(E g).mind.drift.rate l*(t-R)) ≤ mindTrace s probe l
        else mindTrace s probe l ≤ rL+(E g).mind.drift.rate l*(B g).X*(t-R)) →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ (B g).inputs → u ∈ (C g).cellInputs k →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E g).mind.drift u q s i-(C g).load k i| ≤ d g k i)
    (hname : ∀ g, 0 ≤ NL g ∧ NL g ≤ NU g ∧ NU g ≤ R ∧ (E g).mind.reads.outputs name=true)
    (hnameBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, t < NL g → ∀ j,
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).error t j < (E g).mind.reads.actionBar)
    (hnameQual : ∀ g, (E g).mind.reads.actionBar ≤ (Q g).score (NU g) name-(Q g).error (NU g) name)
    (hnameDom : ∀ g, ∀ t ∈ Icc (NL g) (NU g), ∀ j, j ≠ name →
      (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).error t j < (Q g).score t name-(Q g).error t name)
    (hanswer : ∀ g, R ≤ AL g ∧ AL g ≤ AU g ∧ AU g ≤ Ht ∧
      NU g+(E g).mind.pause false ≤ AU g ∧
      (E g).mind.reads.outputs (if later g then yes else no)=true)
    (hanswerBefore : ∀ g, ∀ t ∈ Icc (0 : ℝ) Ht, NL g+(E g).mind.pause false ≤ t →
      t < AL g → ∀ j, (E g).mind.reads.outputs j=true →
      (Q g).score t j+(Q g).refinedError (d g) t j < (E g).mind.reads.actionBar)
    (hanswerQual : ∀ g, (E g).mind.reads.actionBar ≤
      (Q g).score (AU g) (if later g then yes else no)-
        (Q g).refinedError (d g) (AU g) (if later g then yes else no))
    (hanswerDom : ∀ g, ∀ t ∈ Icc (AL g) (AU g), ∀ j, j ≠ (if later g then yes else no) →
      (E g).mind.reads.outputs j=true → (Q g).score t j+(Q g).refinedError (d g) t j <
        (Q g).score t (if later g then yes else no)-(Q g).refinedError (d g) t (if later g then yes else no))
    (hε : ∀ g, (B g).errorProbability < 1/3) :
    (∀ (ν lam A a d t : ℝ), 0 < ν → 0 ≤ a → 0 ≤ d → 0 ≤ t →
      expConv lam 0 (expConv ν 0 (studyPulse A a d)) t=A*probeKernel ν lam (t-a) d) ∧
    (∀ (ν lam d : ℝ), 0 < ν → 0 < lam → 0 < d →
      d < probePeak ν lam d ∧
      StrictMonoOn (fun t ↦ probeKernel ν lam t d) (Icc 0 (probePeak ν lam d)) ∧
      StrictAntiOn (fun t ↦ probeKernel ν lam t d) (Ici (probePeak ν lam d))) ∧
    (∀ g, (rL < rH ∧ 0 ≤ rH ∧
      rL+(E g).mind.drift.rate l*(B g).X*h < rH*Real.exp (-(E g).mind.drift.rate l*h)) ∧
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ (B g).stream ∧
      1-(B g).errorProbability ≤ (E g).ground.μ.real good ∧
      (∀ ω ∈ good,
        (∃ fw ∈ Icc fminus fplus, ((((E g).supportHistory ω).native R true).search 0).event=some (fw,white)) ∧
        (later g=false → ∀ k t, ((((E g).supportHistory ω).native R true).search k).event ≠ some (t,probe)) ∧
        (later g=true → ∃ f ∈ Icc (L g) (U g),
          ((((E g).supportHistory ω).native R true).search 1).event=some (f,probe)) ∧
        (if later g then rH ≤ mindTrace (((E g).supportHistory ω).state R) probe l
          else mindTrace (((E g).supportHistory ω).state R) probe l ≤ rL) ∧
        (∃ t ∈ Icc (NL g) (NU g), (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)) ∧
        (∃ t ∈ Icc (AL g) (AU g), (E g).supportRecord Ht false 1 ω=
          (t,Sum.inl (if later g then yes else no)))) ∧
      let correct := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 0 ω=(t,Sum.inl name)}
      let hit := {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E g).supportRecord Ht false 1 ω=(t,Sum.inl yes)}
      1-(B g).errorProbability ≤ (E g).ground.μ.real correct ∧ 0 < (E g).ground.μ.real correct ∧
      (cond (E g).ground.μ correct).real goodᶜ ≤ (B g).errorProbability/(1-(B g).errorProbability) ∧
      (later g=true → 1-(B g).errorProbability/(1-(B g).errorProbability) ≤
        (cond (E g).ground.μ correct).real hit) ∧
      (later g=false → (cond (E g).ground.μ correct).real hit ≤
        (B g).errorProbability/(1-(B g).errorProbability))) ∧
    ∀ gL gH, later gL=false → later gH=true →
      (cond (E gL).ground.μ {ω | ∃ t ∈ Icc (0 : ℝ) Ht,
          (E gL).supportRecord Ht false 0 ω=(t,Sum.inl name)}).real
        {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E gL).supportRecord Ht false 1 ω=(t,Sum.inl yes)} <
      (cond (E gH).ground.μ {ω | ∃ t ∈ Icc (0 : ℝ) Ht,
          (E gH).supportRecord Ht false 0 ω=(t,Sum.inl name)}).real
        {ω | ∃ t ∈ Icc (0 : ℝ) Ht, (E gH).supportRecord Ht false 1 ω=(t,Sum.inl yes)} := by
  exact StateExperiment.probe_report_on_own_noise
    (E := E) (Ht := Ht) (B := B) (C := C)
    (Q := Q) (hHt := hHt) (later := later) (white := white)
    (probe := probe) (name := name) (yes := yes) (no := no)
    (l := l) (hwp := hwp) (hyn := hyn) (A := A)
    (boost := boost) (lag := lag) (duration := duration) (e0 := e0)
    (er0 := er0) (dT := dT) (R := R) (h := h)
    (rL := rL) (rH := rH) (fminus := fminus) (fplus := fplus)
    (L := L) (U := U) (NL := NL) (NU := NU)
    (AL := AL) (AU := AU) (d := d) (hR := hR)
    (hh := hh) (hend := hend) (hfminus := hfminus) (hff := hff)
    (hfR := hfR) (hparam := hparam) (hstart := hstart) (hfocusRead := hfocusRead)
    (phaseInputs := phaseInputs) (hPhaseInputs := hPhaseInputs) (htargetU := htargetU) (htargetL := htargetL)
    (hwhiteBefore := hwhiteBefore) (hwhiteQual := hwhiteQual) (hwhiteRivals := hwhiteRivals) (hmid := hmid)
    (hlater := hlater) (hkernelLow := hkernelLow) (hkernelHigh := hkernelHigh) (hsep := hsep)
    (hrH := hrH) (hreportSep := hreportSep) (hsupport := hsupport) (hname := hname)
    (hnameBefore := hnameBefore) (hnameQual := hnameQual) (hnameDom := hnameDom) (hanswer := hanswer)
    (hanswerBefore := hanswerBefore) (hanswerQual := hanswerQual) (hanswerDom := hanswerDom) (hε := hε)

end
end MindFormal


namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
open ItoFiltration

/-- 02.20 clause 6 (RP1--RP2); L77. P: Ω,N,n,T,Λ,J and their measurable/
finite instances, M the admitted native data at its declared ranges, i the
activity coordinate, G,Ka,C the loading bounds, ν the positive rate and bar
any deterministic reference endpoint. E: hG,hKa,hC are the global native row/
growth bounds, nonnegative_C gives the nonnegative loading allowance, and hν
the rate condition; zero loading and zero horizon are included. The actual
integration-by-parts convolution equals
its adapted Itô integral, has zero mean, the stated variance bound and sharp
endpoint exponential tail. The unreflected comparison bar+convolution has mean
bar, without conditioning on future floor avoidance. For σ,_hσ only, a constant
native loading gives the exact centered Gaussian law; adapted loading need
not be Gaussian. No actual reflected activity is identified with this free
comparison and no target-at-mean substitution is made. -/
@[clause "02.20" 6]
theorem result_02_20_clause_6_L77 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (M : StateMindData Ω N n T Λ J) {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) (i : Fin N) {C ν : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a (.inr (.inl i)) j) ^ 2 ≤ C ^ 2)
    (nonnegative_C : 0 ≤ C) (hν : 0 < ν) :
    (M.globalConvolution (.inr (.inl i)) ν =ᵐ[M.μ]
      itoVecCont M.sources M.horizon (fun j ↦ mulWeightOn M.horizon
        (fun s (_ : Ω) ↦ expWeight ν M.horizon s)
        (expWeight_predictable ν M.horizon) (expWeight_bound hν.le M.horizon)
        (M.globalRow hG hKa (.inr (.inl i)) hC j)) M.horizon) ∧
    (Integrable (M.globalConvolution (.inr (.inl i)) ν) M.μ ∧
      (∫ ω, M.globalConvolution (.inr (.inl i)) ν ω ∂M.μ) = 0) ∧
    Var[M.globalConvolution (.inr (.inl i)) ν; M.μ] ≤
      C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν)) ∧
    (∀ z : ℝ, 0 < z → M.μ {ω | z ≤ |M.globalConvolution (.inr (.inl i)) ν ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-z ^ 2 /
        (2 * (C ^ 2 * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν))))))) ∧
    (∀ (σ : J → ℝ) (_hσ : ∀ a j, M.amp a (.inr (.inl i)) j = σ j),
      HasLaw (M.globalConvolution (.inr (.inl i)) ν) (gaussianReal 0
        ((∑ j, (σ j) ^ 2) * ((1 - Real.exp (-2 * ν * M.horizon)) / (2 * ν))).toNNReal) M.μ) ∧
    (∀ bar : ℝ, (∫ ω, bar + M.globalConvolution (.inr (.inl i)) ν ω ∂M.μ) = bar) := by
  let := M.probability
  have hm := M.globalConvolution_mean hG hKa (.inr (.inl i)) hC hν.le
  refine ⟨M.globalConvolution_eq_integral hG hKa (.inr (.inl i)) hC hν.le, hm, ?_,
    ?_,
    fun σ hσ ↦ M.globalConvolution_gaussian hG hKa (.inr (.inl i)) hC hν σ hσ, ?_⟩
  · rw [variance_eq_integral hm.1.aemeasurable, hm.2]
    simpa only [sub_zero] using
      M.globalConvolution_second_moment hG hKa (.inr (.inl i)) hC hν
  · intro z hz
    by_cases hH : 0 < M.horizon
    · by_cases hpos : 0 < C
      · exact DecayingNativeNoise.endpoint_tail M hG hKa (.inr (.inl i)) hC hpos hH hν hz
      · have hzero : C = 0 := le_antisymm (le_of_not_gt hpos) nonnegative_C
        simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, div_zero,
          Real.exp_zero, mul_one]
        exact prob_le_one.trans (by norm_num)
    · have hzero : M.horizon = 0 := le_antisymm (le_of_not_gt hH) (by positivity)
      simp only [hzero, NNReal.coe_zero, mul_zero, Real.exp_zero, sub_self,
        zero_div, div_zero, mul_one]
      exact prob_le_one.trans (by norm_num)
  · intro bar
    rw [integral_add (integrable_const bar) hm.1, integral_const, hm.2]
    simp
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 19.50.4; ORDER L78. Admission-and-adapter: a measurable sample space,
the original independent standard Brownian ground and its F0 completion.
Own condition: ε>0 in the precise ST6/ST7/ST13 worked-example family.
Supplied step: none. Admission, canonical presence regularity, the physical
zero-contrast start, strict-past homogeneous bit world, full global native
run, cancellation and normalized Brownian contrast, positive-scale V guard,
native sign-clock records and closed-horizon count identity are proved.
The actual physical-time action count, including the zero act and endpoint
acts, has almost-sure lower rate zero and upper rate one half. This is the
specified constant-positive-independent-noise source example; it asserts
neither an invariant-measure conclusion nor separate attention recurrence. -/
@[clause "19.50" 4]
theorem continued_learning_native_action_rate (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      Filter.liminf (fun H : ℝ ↦
        (UnconfinedActionRate.actionCount (UnconfinedLearning.global ε hε G hG ω)
          H.toNNReal : ℝ)/H) Filter.atTop = 0 ∧
      Filter.limsup (fun H : ℝ ↦
        (UnconfinedActionRate.actionCount (UnconfinedLearning.global ε hε G hG ω)
          H.toNNReal : ℝ)/H) Filter.atTop = 1/2 := by
  filter_upwards [UnconfinedActionRate.ae_native_rates ε hε G hG] with ω hω
  exact hω.2.2.2.2.2


end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 02.20.11; ORDER L78, catalogue appendix F, substantive clause of an M entry.
Admission-and-adapter hypotheses: a measurable sample space, its original
independent Brownian ground, and completion of ambient null sets at F0 for
the solver's common extension. Primitive source hypotheses are all fields of
P: positive activity rate and pool floor, 1/2<=g<1; positive gammaD, gammaR,
gammaW, eta, the single value horizon and trace rate; interior beta; positive
activity, relation and value loadings against three distinct original sources;
equal deterministic measurable nonnegative sensed inputs bounded on every
finite horizon; common nonnegative trace start and common signed relation and
value starts; activity start zero; positive action bar and both positive
pauses. The formulas are ReLU, D=u+gammaD*q, c=r, residue=gammaR*r,
identity response, both primary inputs summed in reward, constant gain,
Y=0, awareness zero, attention bar one, O=x and both outputs. Supplied step:
none. Admission, native focus absence, full RP19 symmetry, zero targets and
identification with the existing same-source reflected OU are derived. RP20's
full half-normal law, integrability, positive mean/reflection bias, exact erfc
tail, both positive-probability outcomes, noise-scale endpoint and native
activity-hit lower bounds, zero conventions, positive limiting scale and
failure of concentration on the zero reference follow. The hit probability
is a lower bound; this constant-loading comparison family supplies no exact
first-passage distribution or universal moving-gain conclusion. -/
@[clause "02.20" 11]
theorem result_02_20_clause_11_L78 (P : SymmetricZeroTarget.Parameters)
    (G : EquationGround Ω SymmetricZeroTarget.Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission (SymmetricZeroTarget.mind P) ∧
    (∀ ω j, (SymmetricZeroTarget.global P G hG ω).event true j = none) ∧
    (∀ ω t, (SymmetricZeroTarget.global P G hG ω).pulse t = 0) ∧
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindActivity ((SymmetricZeroTarget.global P G hG ω).state t) 0 =
        mindActivity ((SymmetricZeroTarget.global P G hG ω).state t) 1 ∧
      mindTrace ((SymmetricZeroTarget.global P G hG ω).state t) 0 =
        mindTrace ((SymmetricZeroTarget.global P G hG ω).state t) 1 ∧
      mindValue ((SymmetricZeroTarget.global P G hG ω).state t) 0 =
        mindValue ((SymmetricZeroTarget.global P G hG ω).state t) 1 ∧
      (∀ i j, mindRelation ((SymmetricZeroTarget.global P G hG ω).state t) i j =
        mindRelation ((SymmetricZeroTarget.global P G hG ω).state t) 0 0) ∧
      (∀ i, normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (SymmetricZeroTarget.global P G hG ω).data
          ((SymmetricZeroTarget.global P G hG ω).input t)
          ((SymmetricZeroTarget.global P G hG ω).pulse t)
          ((SymmetricZeroTarget.global P G hG ω).state t)) i = 0)) ∧
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, ∀ i,
      SymmetricZeroTarget.activityAt P G hG i t ω =
        ReflectedOU.endpoint (SymmetricZeroTarget.rate P) P.G
          (SymmetricZeroTarget.brownian_continuous P G hG) t ω) ∧
    (∀ i (t : ℝ≥0), 0 < t →
      HasLaw (SymmetricZeroTarget.activityAt P G hG i t)
        (ReflectedOU.halfNormal (ReflectedOU.chi P.activity.ν P.G t)) G.μ ∧
      Integrable (SymmetricZeroTarget.activityAt P G hG i t) G.μ ∧
      (∫ ω, SymmetricZeroTarget.activityAt P G hG i t ω ∂G.μ) =
        ReflectedOU.chi P.activity.ν P.G t*Real.sqrt (2/Real.pi) ∧
      referenceActivity P.activity.ν 0 0 t = 0 ∧
      referenceActivity P.activity.ν 0 0 t <
        ∫ ω, SymmetricZeroTarget.activityAt P G hG i t ω ∂G.μ) ∧
    (∀ i (t : ℝ≥0) (b : ℝ), 0 < t → 0 < b →
      G.μ.real {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i t ω} =
        ReflectedOU.erfc (b/(Real.sqrt 2*ReflectedOU.chi P.activity.ν P.G t)) ∧
      0 < G.μ.real {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i t ω} ∧
      0 < G.μ.real {ω | SymmetricZeroTarget.activityAt P G hG i t ω < b} ∧
      (b ≤ ReflectedOU.chi P.activity.ν P.G t →
        ReflectedOU.erfc (1/Real.sqrt 2) ≤
          G.μ.real {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i t ω} ∧
        ReflectedOU.erfc (1/Real.sqrt 2) ≤ G.μ.real {ω | scalarHit b
          (actualScalarPath (SymmetricZeroTarget.data P G hG).toPhysicalNoiseData t i ω)})) ∧
    (∀ i t b ω, scalarHit b
      (actualScalarPath (SymmetricZeroTarget.data P G hG).toPhysicalNoiseData t i ω) ↔
      (scalarNativeSearch t.coe_nonneg b
        (actualScalarPath
          (SymmetricZeroTarget.data P G hG).toPhysicalNoiseData t i ω)).event ≠ none) ∧
    (∀ i ω, SymmetricZeroTarget.activityAt P G hG i 0 ω = 0) ∧
    (∀ i t, G.μ.real {ω | 0 ≤ SymmetricZeroTarget.activityAt P G hG i t ω} = 1) ∧
    (∀ i b, 0 < b → G.μ.real {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i 0 ω} = 0) ∧
    Filter.Tendsto (ReflectedOU.chi P.activity.ν P.G) Filter.atTop
      (nhds (P.G/Real.sqrt (2*P.activity.ν))) ∧
    0 < P.G/Real.sqrt (2*P.activity.ν) ∧
    0 < ReflectedOU.erfc (1/Real.sqrt 2) ∧
    (∀ i, ∃ b : ℝ, 0 < b ∧
      (∀ᶠ t : ℝ in Filter.atTop, ReflectedOU.erfc (1/Real.sqrt 2) ≤
        G.μ.real {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i t.toNNReal ω}) ∧
      ¬ Filter.Tendsto (fun t : ℝ ↦ G.μ.real
        {ω | b ≤ SymmetricZeroTarget.activityAt P G hG i t.toNNReal ω}) Filter.atTop (nhds 0)) := by
  refine ⟨SymmetricZeroTarget.admission P,SymmetricZeroTarget.focus_none P G hG,
    SymmetricZeroTarget.pulse_zero P G hG,?_,
    SymmetricZeroTarget.ae_endpoint_identity P G hG,
    (fun i t ht ↦ ⟨SymmetricZeroTarget.activity_hasLaw P G hG i ht,
      SymmetricZeroTarget.positive_mean P G hG i ht⟩),
    (fun i _ _ ht hb ↦ SymmetricZeroTarget.endpoint_outcomes P G hG i ht hb),
    SymmetricZeroTarget.native_hit_iff P G hG,SymmetricZeroTarget.activity_zero P G hG,
    SymmetricZeroTarget.zero_level P G hG,SymmetricZeroTarget.zero_time_tail P G hG,
    ReflectedOU.chi_tendsto P.activity.ν_pos,
    div_pos P.G_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) P.activity.ν_pos)),
    ReflectedOU.erfc_pos _,SymmetricZeroTarget.nonconcentration P G hG⟩
  filter_upwards [SymmetricZeroTarget.ae_content_symmetry P G hG,
    SymmetricZeroTarget.ae_all_relations P G hG,SymmetricZeroTarget.ae_targets_zero P G hG]
      with ω hs hW ht t ht0
  exact ⟨(hs t ht0).1,(hs t ht0).2.1,(hs t ht0).2.2.1,hW t ht0,ht t ht0⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open scoped NNReal

/-- 02.20.10 RP17--18: for an admitted fixed mind on its original completed
Brownian ground, with actual fixed physical initial information, bounded
deterministic pre-first-action input and constant invertible loading on ALL
noisy I--III coordinates, an accessible absolutely continuous full-state
corridor with D4 and the explicit RP17 finite-energy hold implies the actual
positive-time first native V label by the closed horizon. The complete
conclusion includes the exact absorbing-series and printed positive RP18
prices, the derived preserving radius, disjoint two-outcome lower and upper
bounds, and the strict-open-alternative actual path-support characterization.
Full writers, traces, reflection and arbitrary later causal world feedback are
retained. No actual path/event/probability identity is assumed; this named
constant-loading subclass makes no invertibility-necessity or uniform-price
claim. A worked numerical compatible accessibility case is not yet provided;
the proposed-path and finite-energy holds are explicit source premises. -/
@[clause "02.20" 10]
theorem result_02_20_clause_10_L81 {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (C : AccessibleOutcome.ConstantSetting H Ω N n T Λ) (hH : 0 < H) :
    Accessibility.CompleteConclusion C :=
  Accessibility.complete C hH

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open UnconfinedLearning
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 19.50.1; ORDER L425. Source: 19.50 whole and ST2040.4/ST13,
using ST6/ST7. P: epsilon positive, the original independent Brownian
probability ground G and its F0 completion hG; no supplied writer or
realization. E: exactly the admitted singleton/two-value mind, rates (1,2),
zero physical start and empty released native records, homogeneous strict-past
bit world, and constant positive diagonal loading epsilon on distinct activity,
relation and both value sources, zero on D4. Admission and the compatible
all-time run are constructed. The complete II integral, both III integrals,
D4 derivative and actual received input are retained simultaneously at every
nonnegative time. Both deterministic III writes use delivered error 0; error 1
still enters the actual gain, both values still enter drive and the native
reads, and actual focus pulses and input-changing acts remain. U: none for
this clause. Keep learning means the retained received-outcome writer; no
every-instant nonzero drift, invariant law or arbitrary-noise family is claimed. -/
@[clause "19.50" 1]
theorem continued_learning_received_writers (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission (mind ε) ∧ (mind ε).η = ![1, 2] ∧
    (∀ z b j, (mind ε).amplitude z (valueCoord b) j =
      if j = valueCoord b then ε else 0) ∧
    (∀ u q s,
      (mindValue (assembledDrift (mind ε).drift u q s) 0 0 () =
        (mind ε).drift.presence (mindTrace s 0) * receivedError ε u s 0 ∧
       mindValue (assembledDrift (mind ε).drift u q s) 0 1 () =
        2 * (mind ε).drift.presence (mindTrace s 0) * receivedError ε u s 0) ∧
      (mind ε).drift.gain (fun a b ↦ |assembledResidual (mind ε).drift u s a b|) =
        1 + (1 / 4 : ℝ) *
          (squareSat (receivedError ε u s 0) + squareSat (receivedError ε u s 1))) ∧
    (∀ᵐ ω ∂G.μ,
      (∀ t : ℝ, 0 ≤ t →
        mindRelation ((global ε hε G hG ω).state t) 0 0 =
          (∫ r in (0 : ℝ)..t,
            assembledDrift (mind ε).drift ((global ε hε G hG ω).input r)
              ((global ε hε G hG ω).pulse r) ((global ε hε G hG ω).state r)
                (.inl (0, 0))) + ε * G.brownian (.inl (0, 0)) t.toNNReal ω) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ b : Fin 2,
        mindValue ((global ε hε G hG ω).state t) 0 b () =
          (∫ r in (0 : ℝ)..t, (mind ε).η b * (mind ε).drift.presence
            (mindTrace ((global ε hε G hG ω).state r) 0) *
            receivedError ε ((global ε hε G hG ω).input r)
              ((global ε hε G hG ω).state r) 0) +
          ε * G.brownian (valueCoord b) t.toNNReal ω) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun r ↦ mindTrace ((global ε hε G hG ω).state r) 0 ())
          (mindActivity ((global ε hε G hG ω).state t) 0 -
            mindTrace ((global ε hε G hG ω).state t) 0 ()) (Ici 0) t) ∧
      (∀ H : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (H : ℝ),
        (global ε hε G hG ω).input t = fun _ ↦
          bitRead (actionPast t
            (((global ε hε G hG ω).toFinite H).coupledHistory false).val))) := by
  refine ⟨admission ε hε, rfl, value_loading ε, ?_, ?_⟩
  · exact fun u q s ↦ ⟨received_writers ε u q s, received_gain ε u s⟩
  · filter_upwards [ae_received_relation ε hε G hG,
      ae_received_equations ε hε G hG, ae_global_identification ε hε G hG]
      with ω hr hv hi
    refine ⟨hr, hv, ?_, fun H t ht ↦ input_from_prefix ε hε G hG ω hi.2 H t ht⟩
    intro t ht
    simpa only [global_drift, EquationInstance.drift, mind, mul_one, one_mul] using
      physicalGlobal_trace_derivative (global ε hε G hG ω) t ht 0 ()

/-- 19.50.2; ORDER L425. Source: ST14 in 19.50/ST2040.4. P: epsilon>0,
original independent Brownian ground G, completed at F0 by hG. E: the same
admitted constructed zero-start mind with its actual global writers, world,
native records and constant positive independent loading. U: none. On one
probability-one event the native contrast equals epsilon sqrt(5/4) times its
normalized Brownian motion at ALL nonnegative times. For every deterministic
entering time s and duration t its native increment has Gaussian law with mean
zero and variance 5 epsilon^2 t/4, strictly positive for t>0, and is independent
of every real observable measurable at G's ORIGINAL entering filtration.
No assumed Gaussian contrast, replacement driver or general state-dependent
loading extension is a premise. -/
@[clause "19.50" 2]
theorem continued_learning_native_gaussian (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      contrast ((global ε hε G hG ω).state t) =
        ε * Real.sqrt (5 / 4 : ℝ) * brownian G t.toNNReal ω) ∧
    (∀ s t : ℝ≥0,
      HasLaw (fun ω ↦ contrast ((global ε hε G hG ω).state (s + t)) -
        contrast ((global ε hε G hG ω).state s))
        (gaussianReal 0 (contrastVariance ε t)) G.μ) ∧
    (∀ s t : ℝ≥0, ∀ φ : Ω → ℝ, Measurable[G.filtration s] φ →
      IndepFun φ (fun ω ↦ contrast ((global ε hε G hG ω).state (s + t)) -
        contrast ((global ε hε G hG ω).state s)) G.μ) ∧
    (∀ t : ℝ≥0, 0 < t → 0 < contrastVariance ε t) := by
  refine ⟨?_, native_increment_law ε hε G hG, native_increment_fresh ε hε G hG, ?_⟩
  · filter_upwards [ae_global_identification ε hε G hG] with ω hω
    exact hω.1
  · intro t ht
    change 0 < 5 * ε ^ 2 * (t : ℝ) / 4
    have ht' : 0 < (t : ℝ) := ht
    positivity

/-- 19.50.5; ORDER L425. Source: ST16 in 19.50/ST2040.4, with ST6/ST7
and the activity excursion/attention proof in 19.49/ST2040.3. P: epsilon>0,
the original independent Brownian ground G and its F0 completion hG. E: the
same exact admitted all-time mind and strict-past bit stream, initially level 1,
with full II/III/D4, both actual writers, moving surprise gain, value-dependent
drive and reads, original innovations, actual native pulse and rho=1, theta=2.
The bit is homogeneous: it only counts received acts, every next record
toggles 1/2, with no calendar or noise dependence. The actual input is proved
to read the strict prior native V prefix and takes only those two bounded
levels. On one probability-one event, native IV has a record after EVERY real
deadline, and the original native V count has liminf rate 0 and limsup 1/2
(the retained S401/L78 clause .4). Excursions and eligible releases are derived
on this very path, not assumed of an auxiliary clock. U: none for this clause;
the separate full-current-state invariant obstruction remains open. This is
the source's constant-loading corner, not a general-noise assertion. -/
@[clause "19.50" 5]
theorem continued_learning_native_attention (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission (mind ε) ∧ (mind ε).pause true = 1 ∧ (mind ε).pause false = 2 ∧
    (∀ h : FiniteActionHistory (Fin 1), bitRead h =
      if bitRule.advance false 0 0 (historyTimes h) then 2 else 1) ∧
    (∀ h : FiniteActionHistory (Fin 1), ChronologicalHistory h → ∀ s : ℝ,
      bitRead (recordAction h (RetainedClock.nextIndex h) s 0) = 3 - bitRead h) ∧
    (∀ᵐ ω ∂G.μ,
      (∀ t h, (global ε hε G hG ω).read t h = bitWorld t h ω) ∧
      (∀ H : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (H : ℝ),
        (global ε hε G hG ω).input t = fun _ ↦
          bitRead (actionPast t
            (((global ε hε G hG ω).toFinite H).coupledHistory false).val)) ∧
      (∀ t : ℝ, 0 ≤ t → (global ε hε G hG ω).input t 0 = 1 ∨
        (global ε hε G hG ω).input t 0 = 2) ∧
      (∀ R : ℝ, ∃ j t i, R ≤ t ∧ (global ε hε G hG ω).event true j = some (t, i)) ∧
      Filter.liminf (fun H : ℝ ↦
        (UnconfinedActionRate.actionCount (global ε hε G hG ω) H.toNNReal : ℝ) / H)
          Filter.atTop = 0 ∧
      Filter.limsup (fun H : ℝ ↦
        (UnconfinedActionRate.actionCount (global ε hε G hG ω) H.toNNReal : ℝ) / H)
          Filter.atTop = 1 / 2) := by
  refine ⟨admission ε hε, rfl, rfl, bitRead_batch, bitRead_toggle, ?_⟩
  filter_upwards [ae_global_identification ε hε G hG,
    ae_native_attention ε hε G hG, continued_learning_native_action_rate ε hε G hG]
    with ω hi ha hv
  refine ⟨hi.2, ?_, ?_, ha, hv⟩
  · exact fun H t ht ↦ input_from_prefix ε hε G hG ω hi.2 H t ht
  · intro t ht
    rw [input_from_prefix ε hε G hG ω hi.2 t.toNNReal t
      ⟨ht, by rw [Real.coe_toNNReal t ht]⟩]
    exact bitRead_bounds _

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 15.8.2; ORDER L433. P: a finite complete reference family, every
calculator/jacket/background load, positive sigma/nu/g/S, Q>S, P_H>P_L,
positive targets, finite positive common read headrooms, and high-condition
N deadline. Low-condition N deadline is derived. F's coefficient calibration
and all competing-output exclusions concern the labelled held calculation.
C evaluates M1 at the declared reference preparations for every content,
identifies the same instance's sigma/nu/g, complete value-bank output read,
output mask and bar, and retains G/N as outputs. No admission property is
needed for this reference calculation, which therefore applies to every
admitted instance satisfying these primitive premises. E: zero comparison
start, held reference banks and loads, eligible first V clock at zero and
finite certification horizon; these do not reset the live mind. The two
physical first searches are constructed and every eligible first search has
their event, including the first slot of a native schedule. A common
preparation measure is drawn before assignment; high-set measurability and
both null tie sets are P. No winner, probability gap or native live transfer
is supplied. The conclusion retains the complete price account, all four
transformed targets, exponential equation, logarithmic/unreachable times,
finite N times, ratio test, V's fixed priority at equality, exact cutoff
difference, both share changes, exact probabilities and positive-mass iff.
The full M8--M10 live certificate is separate (15.8.1/.3/.4). Boundary:
equal pools alone give equal reference races, missing switching mass gives
no strict population effect, changing supports/headrooms may offset or
reverse it, and M7 requires independently calibrated context values.
There is no unconditional price effect or valuation inferred from III. -/
@[clause "15.8" 2]
theorem result_15_8_2 {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype Λ] (F : MatchedSaving.ReferenceFamily Ω N)
    (I : EquationInstance N n T Λ J) (C : MatchedSaving.PhysicalReference F I)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (highMeas : MeasurableSet {ω | F.ratio ω < (F.parameters ω).RH})
    (noLowAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RL} = 0)
    (noHighAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RH} = 0) :
    MatchedSaving.ReferenceConclusion F μ ∧
    (∀ ω, F.zL ω = assembledInputs I.drift (C.inputL ω) (C.pulseL ω) (C.stateL ω) ∧
      F.zH ω = assembledInputs I.drift (C.inputH ω) (C.pulseH ω) (C.stateH ω)) ∧
    (∀ ω, ∃ S : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω),
      S.event = (F.searchL ω).event) ∧
    (∀ ω, ∃ S : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω),
      S.event = (F.searchH ω).event) ∧
    (∀ ω (S : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω)),
      S.event = (F.searchL ω).event) ∧
    (∀ ω (S : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω)),
      S.event = (F.searchH ω).event) :=
  C.conclusion μ highMeas noLowAtom noHighAtom

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {EL EH : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- 15.8.1; ORDER L452. P: two admitted original-own-noise experiments
of the same mind on the common preparation measure, complete M1--M5
reference loads including every price/background content, calibrated full
reference value banks and response headrooms, and M8's strict physical
box/coefficient and original state-stopped integrated energy tests. All
correlated native rows are summed before squaring; zero energy has zero
price. The comparison tests range over arbitrary physical box states and
all native focus modes, retaining full II, both III writers and D4. Read
slopes, full-bank Lipschitz budgets, two positive activity-unit errors
and N deadlines are primitive coefficient tests. ORDER L464 repairs the
rival premise to the source's reference/error tube: local activity and
complete-bank read moduli and reference score plus Lx Ex plus Lv Ev below
the action bar. A bound on the reference maximum constructs that clearance;
the derived original activity/bank errors then prove native rival exclusion.
Exclusion on every physical state in the box is not a premise.
The declared horizons cover H, the reference sets are measurable, both
tie sets are null and M10's computed switching-mass surplus is positive.
E: one original finite-run event in each arm, strict compact and innovation
exit removal, entering-state/complete-bank errors, actual first native V
binary completion and inner strip response laws, full population transfer
and the strict displayed M10 lower bound. No good event, trajectory
box, native winner or probability gap is a supplied field. The conclusion
also retains M1--M5 and physical source/first-search identification.
Boundary: this is conditional on the printed complete-pool/representation,
preparation and finite error inequalities, with learned valuations drawn
before assignment. Equal/falling pools, gated targets, absent switch mass,
changing response supports or headrooms do not satisfy the strict matched
premises. Neither a monetary calibration nor any empirical rate follows
from III. Binary reply renormalization is stated separately in 15.8.4. -/
@[clause "15.8" 1]
theorem result_15_8_1 (P : MatchedSaving.IntegratedMatchedPair EL EH H)
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (margin : 0 < P.delta0 - P.zetaL - P.zetaH) :
    MatchedSaving.IntegratedFiniteConclusion P :=
  P.finite_conclusion hL hH deadlineL deadlineH lowMeas highMeas noLowAtom noHighAtom margin

/-- 15.8.3; ORDER L452. The complete M8--M10 finite certificate under
exactly 15.8.1's primitive source data. Each constructed event carries the
original physical compact enclosure, strict joint-exit removal, every
scalar innovation excursion, the full target/activity and III-bank errors,
and the actual first V binary/strip law on that same event. The output
retains both measurable native population error bounds, omissions and the
combined numerator allowances, the computed preparation-gap identity and
Delta0-zetaL-zetaH lower bound and positivity. No pointwise loading cap,
coordinate independence, frozen native writer, supplied event/race/gap or
fitted response proportion replaces the state-stopped integrated brackets.
All original entering errors, continuing II/III/D4 and complete moving
pool/read/rival conditions remain. ORDER L464 uses the reference score
clearance plus local tube moduli for rivals; their original-path errors
construct exclusion. Scope and Boundary are 15.8.1's matched
preparation and full error margin; no direction without those premises is
claimed, and no money/value identification follows from this certificate. -/
@[clause "15.8" 3]
theorem result_15_8_3 (P : MatchedSaving.IntegratedMatchedPair EL EH H)
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (margin : 0 < P.delta0 - P.zetaL - P.zetaH) :
    MatchedSaving.IntegratedFiniteConclusion P :=
  result_15_8_1 P hL hH deadlineL deadlineH lowMeas highMeas noLowAtom noHighAtom margin

/-- 15.8.4; ORDER L452. P is the same original-noise, complete-pool,
full-bank, common-preparation construction as 15.8.1. Both computed zeta
budgets are below one and the stricter reply M10 surplus is positive.
E: retained mass at least 1-zeta and the combined error/omission numerator
budget, absolute reply probability error at most zeta/(1-zeta), and the
literal lower bound Delta0-zetaL/(1-zetaL)-zetaH/(1-zetaH), strictly positive.
The actual first V yes and binary retained sets are used; omissions and
other outputs remain charged once, and the retained denominators are
positive. No independence between preparation, success or omissions is
assumed. Source calibration and reference first-search identifications
remain explicit. Boundary: only the binary-completed instrument receives
this renormalized bound; full-bank read/headroom, rival and complete-pool
premises remain. ORDER L464 replaces whole-box rival exclusion with the
printed reference/error-tube read bounds and clearance, from which the
original-path exclusion is derived. No unconditional price effect or
empirical cost calibration is asserted. -/
@[clause "15.8" 4]
theorem result_15_8_4 (P : MatchedSaving.IntegratedMatchedPair EL EH H)
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (zL : P.zetaL < 1) (zH : P.zetaH < 1)
    (margin : 0 < P.delta0 - P.zetaL / (1 - P.zetaL) - P.zetaH / (1 - P.zetaH)) :
    MatchedSaving.IntegratedSourceConclusion P ∧
    ((1 - P.zetaL ≤ EL.ground.μ.real P.retainedL ∧
      |P.pL - P.pL0 * EL.ground.μ.real P.retainedL| ≤ P.zetaL) ∧
     (1 - P.zetaH ≤ EL.ground.μ.real P.retainedH ∧
      |P.pH - P.pH0 * EL.ground.μ.real P.retainedH| ≤ P.zetaH)) ∧
    (|P.replyL - P.pL0| ≤ P.zetaL / (1 - P.zetaL)) ∧
    (|P.replyH - P.pH0| ≤ P.zetaH / (1 - P.zetaH)) ∧
    P.delta0 - P.zetaL / (1 - P.zetaL) - P.zetaH / (1 - P.zetaH) ≤
      P.replyL - P.replyH ∧ P.replyH < P.replyL := by
  have hp := P.population hL hH deadlineL deadlineH lowMeas highMeas
  exact ⟨P.source_conclusion highMeas noLowAtom noHighAtom,
    ⟨hp.1.2, hp.2.2⟩,
    P.reply_gap hL hH deadlineL deadlineH lowMeas highMeas noHighAtom zL zH margin⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 15.8.5; ORDER L452. P: the same complete physical M1--M5 reference,
common-preparation original-own-noise pair, full M8 coefficient/integrated
bracket and read/rival/deadline conditions as 15.8.1, measurable reference
sets, null reference ties and both zeta budgets below one. M adds M6's
independently learned cost/benefit calibration using one declared scalar
projection of the complete horizon/element bank in the actual output read;
no monetary unit, learned valuation or response proportion is inferred
from III. E: both exact cost cutoffs and their positive full-pool scale,
cutoffs below learned benefit, the headroom/ratio equivalences and no
reference travel when cost is at least benefit. If the population lies
above that floor, reference rates are zero and each original native yes
rate is at most zeta, or zeta/(1-zeta) for binary-completed replies.
The additional fixed-other-parameters/continuous-cost case is retained as
a quantified consequence: fixed two cutoffs and null cost atoms yield the
same cost CDF difference, with actual native and reply error allowances.
The CDF distribution remains declared, not fitted; no uniform law is
assumed. All full-bank/writer/complete-pool/native first-V conditions
remain. ORDER L464 derives rival exclusion from the printed reference
score plus activity/bank error bill and local tube moduli, with no
whole-box exclusion premise. Boundary: only the reference floor is
exactly zero; live errors remain possible, equal or reversed pool/support/value conditions do not
acquire a strict direction, and the replication's rates establish no
unmeasured cost explanation. -/
@[clause "15.8" 5]
theorem result_15_8_5 {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {EL EH : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (P : MatchedSaving.IntegratedMatchedPair EL EH H)
    (M : MatchedSaving.MonetaryCalibration P.physical)
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (zL : P.zetaL < 1) (zH : P.zetaH < 1) :
    MatchedSaving.IntegratedMonetaryConclusion P M :=
  P.monetary_conclusion M hL hH deadlineL deadlineH lowMeas highMeas noLowAtom noHighAtom zL zH

end
end MindFormal
