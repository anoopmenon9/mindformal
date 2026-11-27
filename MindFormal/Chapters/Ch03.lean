import MindFormal.Chapters.Ch03.ObservedRethinking
import MindFormal.Chapters.Ch03.Proofs
import MindFormal.Run.ChapterBundles
import MindTag
import MindFormal.Run.ReferenceConvolution
import MindFormal.Chapters.Ch03.ClauseProofs
import MindFormal.Chapters.Ch03.SheetLearning
import MindFormal.Chapters.Ch03.Confidence
import MindFormal.Equations.PulseIllustrations
import MindFormal.Example.TiedOutputs
import MindFormal.Chapters.Ch03.RouteChain
import MindFormal.Chapters.Ch03.RouteChainHeld
import MindFormal.Chapters.Ch03.LargestFirst
import MindFormal.Chapters.Ch03.FirstChoiceCertificate
import MindFormal.Chapters.Ch03.Separating
import MindFormal.Run.StateAdapter
import MindFormal.Run.OwnCorridor
import MindFormal.Chapters.Ch03.InspectionTiming.Complete
import MindFormal.Chapters.Ch03.InspectionTiming.CalibrationNative
import MindFormal.Chapters.Ch03.InspectionTiming.OutsideNative
import MindFormal.Chapters.Ch03.InspectionTiming.CreditComplete
import MindFormal.Chapters.Ch03.Certainty.Complete
import MindFormal.Example.AwarenessBinding.NativeCompatibility
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 3's statements: every theorem tagged for a chapter 3 entry, with its reading (its docstring)
and its tag. A theorem about noise applies its general form (`…_general`, for any case of noise
meeting the interface) at constant noise, and the `…_state` theorems at the experiment on the mind's
own noise (`StateExperiment`). The general forms, and the definitions and lemmas the clause theorems
use, are in `Chapters/Ch03/Proofs` and `Chapters/Ch03/ClauseProofs`. Six supporting theorems tagged
for chapter 3 clauses sit in the lower modules that use them: `safeForever_fixed` (03.2.4,
`Equations/Histories`), `safeThrough_stabilizes_iff` (03.2.5, `Equations/PassageContinuation`),
`live_03_7_hit_iff` (03.7.1, `Chapters/Ch03/Passage`), `native_focus_contact` (03.10.5,
`Equations/NativeCompletion`), `largest_target_limit_read` (03.12.3, `Equations/TargetCompletion`)
and `highestValue_initial_iff` (03.19.3, `Equations/FirstCrossing`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.1; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission, constant
amplitudes, Brownian probability ground, completion, constructed world and measurable
physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon, verified
reference and control; run is computed by admittedConstantData and output regularity follows
from admission. AdmittedPressCase expands C and baselineRun by that same rule, then its own
count/group conditions and named native press-floor identification. Finite indices and the
ambient measurable space are type parameters. admission-and-adapter: experiment. own
condition: Out, value. supplied step: none. 03.1: a constant measurable observation of a
probability-distributed run has a point-mass distribution, even if the run itself has
nonzero innovations. This is a read/distribution fact, not a construction of a stochastic
process. -/
@[clause "03.1"]
theorem result_03_1_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {Out : Type*}
    [MeasurableSpace Out]
    (value : Out) :
    observationDistribution ⟨fun _ ↦ value, measurable_const⟩ (experiment.data.μ) = Measure.dirac
      value :=
  result_03_1_reference_general experiment.toNoise value

/-- 03.2; ORDER 1889. admission-and-adapter: none. own condition: S, F, B, A, hsafe, hinv.
supplied step: none. 03.2: every forward-invariant safe set is contained in the indefinitely
safe histories. Together with the fixed-set identity this proves greatestness for the
deterministic reference, without presupposing the conclusion.  This is general reference
algebra. Admission/ground/world/start would be unused; the record states the missing
admitted-specific reference identification. -/
@[clause "03.2" 4]
theorem result_03_2_reference {S : Type*}
    (F : S → S)
    (B A : Set S)
    (hsafe : A ⊆ B)
    (hinv : Set.MapsTo F A A) :
    A ⊆ safeForever F B := by
  exact safeForever_greatest (S := S) (F := F) (B := B) (A := A) (hsafe := hsafe) (hinv := hinv)

/-- 03.7; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission, constant
amplitudes, Brownian probability ground, completion, constructed world and measurable
physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon, verified
reference and control; run is computed by admittedConstantData and output regularity follows
from admission. AdmittedPressCase expands C and baselineRun by that same rule, then its own
count/group conditions and named native press-floor identification. Finite indices and the
ambient measurable space are type parameters. admission-and-adapter: experiment. own
condition: a, b, h, k, hh, ha, hk, hb. supplied step: none. 03.7. For two reference options
starting at zero with a common positive rate and positive requirements strictly below their
respective targets, the first option's logarithmic arrival time is no greater exactly when
its need-to-target fraction is no greater. This is 03.7's two-option reference ordering. -/
@[clause "03.7" 8]
theorem result_03_7_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {a b h k : ℝ}
    (hh : 0 < h)
    (ha : h < a)
    (hk : 0 < k)
    (hb : k < b) :
    passageTime (experiment.data.data.activity.ν) a 0 h ≤ passageTime
      (experiment.data.data.activity.ν) b 0 k ↔ h / a ≤ k / b :=
  result_03_7_reference_general experiment.toNoise hh ha hk hb

/-- 03.10; ORDER 1889. admission-and-adapter: none. own condition: N, score, ω, release, H, t,
search, i, he, hstart. supplied step: none. 03.10: for a supplied action search with guards
equal to score minus a common threshold, if all scores start strictly below threshold and
(t,i) is recorded, i's score equals threshold and every other score is no larger. This
proves the action maximum-contact clause without assuming a differentiable path or
independent noises.  This is general reference algebra. Admission/ground/world/start would
be unused; the record states the missing admitted-specific reference identification. -/
theorem result_03_10_reference {N : ℕ}
    {score : ℝ → Fin N → ℝ}
    {ω release H t : ℝ}
    (search : NativeSearch (fun s j ↦ score s j - ω) score release H)
    (i : Fin N)
    (he : search.event = some (t, i))
    (hstart : ∀ j, score release j < ω) :
    score t i = ω ∧ ∀ j, score t j ≤ ω := by
  exact native_action_contact (N := N) (score := score) (ω := ω) (release := release) (H := H) (t
    := t) (search := search) (i := i) (he := he) (hstart := hstart)

/-- 03.12; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: N, target, read, ω, H, ha, hc, hm, hne, hn, i, hi, hmax, hp, hH,
search. supplied step: none. 03.12: assume nonnegative constant targets, a positive common
rate, a continuous read nondecreasing on nonnegative activity, a nonempty qualifying set
whose infimum is positive, and a specified largest target above that infimum winning all
equal-target priority ties. If its logarithmic arrival is within H, every supplied native
action search from zero for these rest-started reference paths selects that label at exactly
that arrival. This proves the whole held first-choice branch, including arbitrary
unreachable rivals; the live C2-C8 certificate is separate. -/
@[clause "03.12" 1]
theorem result_03_12_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {N : ℕ}
    (target : Fin N → ℝ)
    (read : ℝ → ℝ)
    {ω H : ℝ}
    (ha : ∀ j, 0 ≤ target j)
    (hc : Continuous read)
    (hm : MonotoneOn read (Set.Ici 0))
    (hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x})
    (hn : 0 < scoreRequirement read ω)
    (i : Fin N)
    (hi : scoreRequirement read ω < target i)
    (hmax : ∀ j, target j ≤ target i)
    (hp : ∀ j, target j = target i → i ≤ j)
    (hH : passageTime (experiment.data.data.activity.ν) (target i) 0 (scoreRequirement read ω) ≤
      H)
    (search : NativeSearch
      (fun t j ↦ read (referenceActivity (experiment.data.data.activity.ν) (target j) 0 t) - ω)
      (fun t j ↦ read (referenceActivity (experiment.data.data.activity.ν) (target j) 0 t)) 0 H) :
    search.event = some (passageTime (experiment.data.data.activity.ν) (target i) 0
      (scoreRequirement read ω), i) :=
  result_03_12_reference_general experiment.toNoise target read ha hc hm hne hn i hi hmax hp hH
    search

/-- 03.14; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: a, c, t, d. supplied step: none. 03.14 D2: successive factorial
envelopes differentiate to νc times the preceding envelope. This identity supplies the
route-depth induction rather than assuming the desired polynomial delay bound. -/
@[clause "03.14"]
theorem result_03_14_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (a c t : ℝ)
    (d : ℕ) :
    HasDerivAt (depthEnvelope a c (experiment.data.data.activity.ν) (d + 1))
      ((experiment.data.data.activity.ν) * c * depthEnvelope a c (experiment.data.data.activity.ν)
      d t) t :=
  result_03_14_reference_general experiment.toNoise a c t d

/-- 03.15; ORDER 1890, S123 F6. admission-and-adapter: I. own condition: items, hne, word,
patch, h. supplied step: none. For a finite nonempty item set, if each word-condition
value exceeds its patch-condition value, the sum of those differences is strictly
positive. This is the numerical-sum ingredient of 03.15; interpreting the values as
matched experimental times is separate. -/
@[clause "03.15"]
theorem result_03_15_reference {I : Type*}
    (items : Finset I)
    (hne : items.Nonempty)
    (word patch : I → ℝ)
    (h : ∀ i ∈ items, patch i < word i) :
    0 < ∑ i ∈ items, (word i - patch i) := by
  exact sheet_delay_pos (I := I) (items := items) (hne := hne) (word := word) (patch := patch) (h
    := h)

/-- 03.18; ORDER 1890, S123 F7. admission-and-adapter: none. own condition: need, a, b, c, d,
hh. supplied step: none. For positive requirement h and arbitrary real a,b,c,d,
h(1−b/a)<h(1−d/c) exactly when d/c<b/a, with Lean assigning zero to division by zero.
Identifying these expressions with confidence at an actual answer requires the positive
answer targets and the reference-to-report conditions of 03.18. -/
@[clause "03.18"]
theorem result_03_18_reference {need a b c d : ℝ}
    (hh : 0 < need) :
    need * (1 - b / a) < need * (1 - d / c) ↔ d / c < b / a := by
  exact confidence_ratio_order (need := need) (a := a) (b := b) (c := c) (d := d) (hh := hh)

/-- 03.19; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: N, target, start, need, U, hs. supplied step: none. 03.19:
allowing unreachable rivals, a highest-value finite first choice exists exactly when a
highest-value label wins the finite-fraction priority test. Values are fixed beforehand; all
starts are below finite requirements, and the common rate is positive. No finite fraction
therefore means no action. -/
@[clause "03.19" 4]
theorem result_03_19_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {N : ℕ}
    (target start need U : Fin N → ℝ)
    (hs : ∀ j, start j < need j) :
    (∃ i, (∃ t, FirstAt (fun j ↦ referenceActivity (experiment.data.data.activity.ν) (target j)
      (start j)) need t i) ∧
      (∀ j, U j ≤ U i)) ↔
    (∃ i, ReachableWinner target start need i ∧ (∀ j, U j ≤ U i)) :=
  result_03_19_reference_general experiment.toNoise target start need U hs

/-- 03.12; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: i, aStar, γ, h, hread, hout, herr. supplied step:
heldTargetCalibration. Retained result, with the scope corrections below: 03.12 C3/C10:
the activity-only read hread, output membership hout, computed state error herr below the
displayed mu and heldTargetCalibration give the actual first label by the chosen horizon.
The held-target-to- reference identification remains supplied. This does not give the
sharper C8 constants. Omitted _hH: the particular logarithmic source horizon; calibrated
reference envelopes already suffice at the stated horizon. Omitted ν: rate used only by
the omitted horizon marker. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R176: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "03.12" if heldTargetCalibration]
theorem result_03_12_live (C : AdmittedFrozen Ω N n T Λ J)
    (i : Fin N)
    (aStar γ h : ℝ)
    (hread : LiveActivityRead C.run h)
    (hout : C.run.data.reads.outputs i = true)
    (herr : C.run.control.error < min (h*γ/(2*aStar-γ)) ((aStar-h)/2))
    (heldTargetCalibration :
      h+min (h*γ/(2*aStar-γ)) ((aStar-h)/2) ≤
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg C.run.horizon (.inr (.inl i)) ∧
      ∀ j, j ≠ i → C.run.data.reads.outputs j = true → ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl j)) ≤
          h-min (h*γ/(2*aStar-γ)) ((aStar-h)/2)) :
    1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 i 0 C.run.horizon) :=
  result_03_12_live_general C.toNoise i aStar γ h hread hout herr heldTargetCalibration

/-- 03.14; ORDER 1890, S123 F8. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, head, h, μ, hread,
hout, herr, D3winner, D3rivals. supplied step: none. For any eligible designated content,
an activity-based qualification read, state error below μ, reference activity at least h+μ
at the horizon and every other eligible output at most h−μ throughout the interval imply
that content is the first act by the horizon with probability at least 1−ε. These are the
entry's supplied margin conditions; a chain construction and the sharper coefficient
certificate are separate. -/
@[clause "03.14"]
theorem result_03_14_live (C : AdmittedFrozen Ω N n T Λ J)
    (head : Fin N)
    {h μ : ℝ}
    (hread : LiveActivityRead C.run h)
    (hout : C.run.data.reads.outputs head = true)
    (herr : C.run.control.error < μ)
    (D3winner : h+μ ≤
      C.run.reference.path.IccExtend C.run.horizon.coe_nonneg C.run.horizon (.inr (.inl head)))
    (D3rivals : ∀ j, j ≠ head → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.reference.path.IccExtend C.run.horizon.coe_nonneg t (.inr (.inl j)) ≤ h-μ) :
    1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 head 0 C.run.horizon) :=
  result_03_14_live_general C.toNoise head hread hout herr D3winner D3rivals

/-- 03.19; ORDER 1890, S123 F9. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, winner, μ, hout,
herr, OC13winner, OC13rivals. supplied step: none. Given an eligible winner, output-score
error below μ, its reference score at least the action bar plus μ at the horizon and all
eligible rivals at most the bar minus μ throughout the interval, the constructed good
event lies inside the event that winner acts first by that horizon, whose probability is
at least 1−ε. These are the entry's score-margin conditions, with no extra supplied
identification; this theorem alone says nothing about highest value. ORDER 1890 hypothesis
review: C.reference: admission-and-adapter (R176: verified reference/control restrict the
application; their source identification remains separate.); C.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "03.19"]
theorem result_03_19_live (C : AdmittedFrozen Ω N n T Λ J)
    (winner : Fin N)
    {μ : ℝ}
    (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar+μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar-μ) :
    C.run.good ⊆ C.run.act 0 winner 0 C.run.horizon ∧
      1-C.run.control.failure ≤ C.run.data.μ.real (C.run.act 0 winner 0 C.run.horizon) :=
  result_03_19_live_general C.toNoise winner hout herr OC13winner OC13rivals

/-- 03.19; ORDER 1890, S123 F10. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, winner, w, τ, μ,
hout, herr, OC13winner, OC13rivals, OC14. supplied step: none. With the same first-choice
score margins, fix one horizon τ and element weights w, and require its winner's reference
weighted value to exceed every other eligible output throughout the interval by more than
2 times the state error times Σ|w|. With probability at least 1−ε the winner acts first by
the horizon and its actual weighted value at that τ exceeds every eligible rival
throughout; the entry's general sum over horizons is not this theorem. ORDER 1890
hypothesis review: C.reference: admission-and-adapter (R176: verified reference/control
restrict the application; their source identification remains separate.); C.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.). -/
@[clause "03.19"]
theorem result_03_19_live_value (C : AdmittedFrozen Ω N n T Λ J)
    (winner : Fin N)
    (w : Fin n → ℝ)
    (τ : T)
    {μ : ℝ}
    (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar+μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar-μ)
    (OC14 : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      2*(∑ b, |w b|)*C.run.control.error <
        C.run.referenceUtility w τ winner t-C.run.referenceUtility w τ j t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act 0 winner 0 C.run.horizon ∧
      ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.utility w τ j z t < C.run.utility w τ winner z t} :=
  result_03_19_live_value_general C.toNoise winner w τ hout herr OC13winner OC13rivals OC14

/-- 03.2; ORDER 1890, S123 F11. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C, S. own condition: N, n, times, history,
hhistory, killed, k. supplied step: killedKernelIdentification. For any sequence of
nonnegative observation times and measurable history encodings, assume the explicitly
supplied kernel advances each actual surviving encoded-history distribution to the next.
The distribution at step k is then its k-fold iterate, and actual survival probability is
that iterate's total mass; the kernel identification is supplied and no complete-history
representation is proved. ORDER 1890 hypothesis review: C.reference: admission-and-adapter
(R176: verified reference/control restrict the application; their source identification
remains separate.); C.control: admission-and-adapter (R176: verified reference/control
restrict the application; their source identification remains separate.). -/
@[clause "03.2" if killedKernelIdentification]
theorem result_03_2_live_killed (C : AdmittedFrozen Ω N n T Λ J)
    {S : Type*}
    [MeasurableSpace S]
    (times : ℕ → ℝ≥0)
    (history : ℕ → Ω → S)
    (hhistory : ∀ k, Measurable (history k))
    (killed : ProbabilityTheory.Kernel S S)
    (k : ℕ)
    (killedKernelIdentification : ∀ k,
      C.run.survivingLaw times history (k+1) =
        (C.run.survivingLaw times history k).bind (fun s ↦ killed s)) :
    C.run.survivingLaw times history k =
      (fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
        (C.run.survivingLaw times history 0) ∧
      C.run.data.μ (C.run.safe (times k)) =
        ((fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
          (C.run.survivingLaw times history 0)) univ :=
  result_03_2_live_killed_general C.toNoise times history hhistory killed k
    killedKernelIdentification

/-- 03.7; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: none. supplied step: none. 03.7 P2: on the
constructed run, the probability of a first act by H minus the probability of
qualification at H equals the mass of acted paths unqualified at H. The deadline set
inclusion and its measurability are proved from the actual continuous native read, not
supplied as event assumptions. ORDER 1890 hypothesis review: C.reference:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); C.control: admission-and-adapter (R176: verified
reference/control restrict the application; their source identification remains
separate.). -/
@[clause "03.7" 2]
theorem result_03_7_live_probability (C : AdmittedFrozen Ω N n T Λ J) :
    C.run.qualifies C.run.horizon ⊆ C.run.hit ∧
      C.run.data.μ.real C.run.hit-C.run.data.μ.real (C.run.qualifies C.run.horizon) =
        C.run.data.μ.real (C.run.hit \ C.run.qualifies C.run.horizon) :=
  result_03_7_live_probability_general C.toNoise

/-- 03.7; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: C. own condition: z, hz. supplied step: none. 03.7 P2 recent act: a
qualifying actual deadline forces a recorded act in (H-theta,H]. The last occupied slot is
derived by the native finite index cap and a least empty slot; no last-act or terminal-
record hypothesis remains. The result uses the actual constructed schedule and record on
primitive C. ORDER 1890 hypothesis review: C.reference: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); C.control: admission-and-adapter (R176: verified reference/control restrict
the application; their source identification remains separate.). -/
@[clause "03.7" 4]
theorem result_03_7_live_recent (C : AdmittedFrozen Ω N n T Λ J)
    {z : Ω}
    (hz : z ∈ C.run.qualifies C.run.horizon) :
    ∃ k t i, C.run.record k z = (t,Sum.inl i) ∧
      (C.run.horizon : ℝ)-C.run.data.pause false < t ∧ t ≤ C.run.horizon :=
  result_03_7_live_recent_general C.toNoise hz

/-- 03.15; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: CI, CN. own condition: m, SI, SN, sameMeasure. supplied step:
SI.itemScoreCalibration, SI.sheetCompletionCalibration, SN.itemScoreCalibration,
SN.sheetCompletionCalibration. Retained result, with the scope corrections below: 03.15
finite comparison: the two source sheet certificates SI,SN contain itemScoreCalibration
and sheetCompletionCalibration; sameMeasure places both experiments on the same measure.
The actual scored-time difference is at least SI.lower-SN.upper except on the union
failure event. This bound need not be positive, and it does not imply a mean order or
completion. Omitted _sourceGap: positivity of the displayed separation; the non-strict
lower-bound theorem also holds when that separation is nonpositive. ORDER 1890 hypothesis
review: CI.reference: admission-and-adapter (R176: verified reference/control restrict the
application; their source identification remains separate.); CI.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); CN.reference: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); CN.control: admission-and-adapter (R176: verified reference/control restrict
the application; their source identification remains separate.). -/
@[clause "03.15" if SI.itemScoreCalibration SI.sheetCompletionCalibration SN.itemScoreCalibration
  SN.sheetCompletionCalibration]
theorem result_03_15_live_finite (CI CN : AdmittedFrozen Ω N n T Λ J)
    {m : ℕ}
    (SI : LiveSheetCertificate CI.run m)
    (SN : LiveSheetCertificate CN.run m)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) :
    CI.run.data.μ.real (CI.run.good ∩ CN.run.good)ᶜ ≤
      CI.run.control.failure+CN.run.control.failure ∧
      1-(CI.run.control.failure+CN.run.control.failure) ≤
        CI.run.data.μ.real {z | SI.lower-SN.upper ≤ SI.score z-SN.score z} :=
  result_03_15_live_finite_general CI.toNoise CN.toNoise SI SN sameMeasure

/-- 03.15; ORDER 1890, S123 F12. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, CI, CN. own condition: N, n, m, SI, SN,
sameMeasure, sourceGap, slowIntegrable, fastL2, M, hM, secondMoment, tailMargin. supplied
step: SI.itemScoreCalibration, SI.sheetCompletionCalibration, SN.itemScoreCalibration,
SN.sheetCompletionCalibration. For two experiments on the same measure with supplied item
and sheet-completion calibrations, assume the interference score is integrable, the
neutral score is square-integrable with second moment at most M², M≥0, and
Δ=SI.lower−SN.upper>0 satisfies M√ε<(1−ε)Δ, with ε the sum of the two failure bounds. The
neutral mean is strictly below the interference mean for these defined corrected-time
scores; absence scores zero and completed-response means still require completion. The old
unused markers _completion remain omitted; their properties are not inferred. ORDER 1890
hypothesis review: CI.reference: admission-and-adapter (R176: verified reference/control
restrict the application; their source identification remains separate.); CI.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); CN.reference: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); CN.control: admission-and-adapter (R176: verified reference/control restrict
the application; their source identification remains separate.). -/
@[clause "03.15" 2 if SI.itemScoreCalibration SI.sheetCompletionCalibration SN.itemScoreCalibration
  SN.sheetCompletionCalibration]
theorem result_03_15_live_mean (CI CN : AdmittedFrozen Ω N n T Λ J)
    {m : ℕ}
    (SI : LiveSheetCertificate CI.run m)
    (SN : LiveSheetCertificate CN.run m)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ)
    (sourceGap : 0 < SI.lower-SN.upper)
    (slowIntegrable : Integrable SI.score CI.run.data.μ)
    (fastL2 : MemLp SN.score 2 CI.run.data.μ)
    {M : ℝ}
    (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN.score z^2 ∂CI.run.data.μ) ≤ M^2)
    (tailMargin : M*Real.sqrt (CI.run.control.failure+CN.run.control.failure) <
      (1-(CI.run.control.failure+CN.run.control.failure))*(SI.lower-SN.upper)) :
    (∫ z, SN.score z ∂CN.run.data.μ) < ∫ z, SI.score z ∂CI.run.data.μ :=
  result_03_15_live_mean_general CI.toNoise CN.toNoise SI SN sameMeasure sourceGap slowIntegrable
    fastL2 hM secondMoment tailMargin

/-- 03.18; ORDER 1890, S123 F13. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, CL, CH. own condition: N, n, kL, kH, A, B,
hne, lowGroup, highGroup. supplied step: lowGroup.ratingGroupIdentification,
lowGroup.groupFailureBudget, lowGroup.groupLeadRetentionCalibration,
highGroup.ratingGroupIdentification, highGroup.groupFailureBudget,
highGroup.groupLeadRetentionCalibration. For distinct A and B and the two positive
reported groups with their supplied rating and retention identifications, the low group
answers B in its response window with probability at least 1−pL and the high group answers
A in its window with probability at least 1−pH. Their probabilities of an answer different
from A differ by at least 1−pL−pH; a positive difference additionally needs pL+pH<1, and
no mean is concluded. ORDER 1890 hypothesis review: CL.reference: admission-and-adapter
(R176: verified reference/control restrict the application; their source identification
remains separate.); CL.control: admission-and-adapter (R176: verified reference/control
restrict the application; their source identification remains separate.); CH.reference:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); CH.control: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); lowGroup.groupFailureBudget: supplied step (R176: FR8 probability budget is a
derived supplied step.); highGroup.groupFailureBudget: supplied step (R176: FR8
probability budget is a derived supplied step.). -/
@[clause "03.18" 3 if lowGroup.ratingGroupIdentification lowGroup.groupFailureBudget
  lowGroup.groupLeadRetentionCalibration highGroup.ratingGroupIdentification
  highGroup.groupFailureBudget highGroup.groupLeadRetentionCalibration]
theorem result_03_18_live_finite (CL CH : AdmittedFrozen Ω N n T Λ J)
    (kL kH : ℕ)
    (A B : Fin N)
    (hne : B ≠ A)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A) :
    1-lowGroup.failure ≤ lowGroup.law.real {z |
      lowGroup.time z ∈ Icc lowGroup.lower lowGroup.upper ∧
      ((CL.run.data.toPhysicalBrownianData.globalData z).event false kL).map Prod.snd = some B} ∧
    1-highGroup.failure ≤ highGroup.law.real {z |
      highGroup.time z ∈ Icc highGroup.lower highGroup.upper ∧
      ((CH.run.data.toPhysicalBrownianData.globalData z).event false kH).map Prod.snd = some A} ∧
    1-lowGroup.failure-highGroup.failure ≤
      lowGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CL.run.data.toPhysicalBrownianData.globalData z).event false kL).map Prod.snd = some j}-
      highGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CH.run.data.toPhysicalBrownianData.globalData z).event false kH).map Prod.snd = some j} :=
  result_03_18_live_finite_general CL.toNoise CH.toNoise kL kH A B hne lowGroup highGroup

/-- 03.18; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that
same rule, then its own count/group conditions and named native press-floor
identification. Finite indices and the ambient measurable space are type parameters.
admission-and-adapter: CL, CH. own condition: kL, kH, A, B, lowGroup, highGroup. supplied
step: lowGroup.ratingGroupIdentification, lowGroup.groupLeadRetentionCalibration,
highGroup.ratingGroupIdentification, highGroup.groupLeadRetentionCalibration. Retained
result, with the scope corrections below: 03.18 finite comparison: the two positive
reported groups, their ratingGroupIdentification and groupLeadRetentionCalibration fields
and their conditioned failure budgets give the displayed non-strict difference bound on
product draws. Positivity and a mean order are not inferred. Omitted _sourceGap:
positivity of the displayed separation; the non-strict lower-bound theorem also holds when
that separation is nonpositive. ORDER 1890 hypothesis review: CL.reference:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); CL.control: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); CH.reference: admission-and-adapter (R176: verified reference/control restrict
the application; their source identification remains separate.); CH.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); lowGroup.groupFailureBudget: supplied step
(R176: FR8 probability budget is a derived supplied step.); highGroup.groupFailureBudget:
supplied step (R176: FR8 probability budget is a derived supplied step.). -/
@[clause "03.18" if lowGroup.ratingGroupIdentification lowGroup.groupFailureBudget
  lowGroup.groupLeadRetentionCalibration highGroup.ratingGroupIdentification
  highGroup.groupFailureBudget highGroup.groupLeadRetentionCalibration]
theorem result_03_18_live_time_order (CL CH : AdmittedFrozen Ω N n T Λ J)
    (kL kH : ℕ)
    (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A) :
    1-(lowGroup.failure+highGroup.failure) ≤
      (lowGroup.law.prod highGroup.law).real {z | lowGroup.lower-highGroup.upper ≤
        lowGroup.time z.1-highGroup.time z.2} :=
  result_03_18_live_time_order_general CL.toNoise CH.toNoise kL kH A B lowGroup highGroup

/-- 03.18; ORDER 1890, S123 F14. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, CL, CH. own condition: N, n, kL, kH, A, B,
lowGroup, highGroup, lowIntegrable, highL2, M, hM, secondMoment, sourceGap, tailMargin.
supplied step: lowGroup.ratingGroupIdentification, lowGroup.groupFailureBudget,
lowGroup.groupLeadRetentionCalibration, highGroup.ratingGroupIdentification,
highGroup.groupFailureBudget, highGroup.groupLeadRetentionCalibration. For the two
positive reported groups with supplied rating and retention identifications, assume the
low-group elapsed score is integrable, the high-group score is square-integrable with
second moment at most M², M≥0, and Δ=low.lower−high.upper>0 satisfies M√p<(1−p)Δ for
p=pL+pH. The high-group conditional mean elapsed score is strictly smaller; elapsed score
is the defined global action time minus the prompt, including its absence convention, and
completion is not proved. The old unused markers _completionL, _completionH remain
omitted; their properties are not inferred. ORDER 1890 hypothesis review: CL.reference:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); CL.control: admission-and-adapter (R176:
verified reference/control restrict the application; their source identification remains
separate.); CH.reference: admission-and-adapter (R176: verified reference/control restrict
the application; their source identification remains separate.); CH.control:
admission-and-adapter (R176: verified reference/control restrict the application; their
source identification remains separate.); lowGroup.groupFailureBudget: supplied step
(R176: FR8 probability budget is a derived supplied step.); highGroup.groupFailureBudget:
supplied step (R176: FR8 probability budget is a derived supplied step.). -/
@[clause "03.18" 1 if lowGroup.ratingGroupIdentification lowGroup.groupFailureBudget
  lowGroup.groupLeadRetentionCalibration highGroup.ratingGroupIdentification
  highGroup.groupFailureBudget highGroup.groupLeadRetentionCalibration]
theorem result_03_18_live_mean (CL CH : AdmittedFrozen Ω N n T Λ J)
    (kL kH : ℕ)
    (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B)
    (highGroup : LiveConfidenceGroup CH.run kH A)
    (lowIntegrable : Integrable lowGroup.time lowGroup.law)
    (highL2 : MemLp highGroup.time 2 highGroup.law)
    {M : ℝ}
    (hM : 0 ≤ M)
    (secondMoment : (∫ z, highGroup.time z^2 ∂highGroup.law) ≤ M^2)
    (sourceGap : 0 < lowGroup.lower-highGroup.upper)
    (tailMargin : M*Real.sqrt (lowGroup.failure+highGroup.failure) <
      (1-(lowGroup.failure+highGroup.failure))*(lowGroup.lower-highGroup.upper)) :
    (∫ z, highGroup.time z ∂highGroup.law) < ∫ z, lowGroup.time z ∂lowGroup.law :=
  result_03_18_live_mean_general CL.toNoise CH.toNoise kL kH A B lowGroup highGroup lowIntegrable
    highL2 hM secondMoment sourceGap tailMargin

/-- 03.1: admission-and-adapter: E with all seven foundation inputs. Own conditions: measurable
output type Out and fixed read value. Supplied steps: none. A constant observation on the
admitted experiment's probability space has its point-mass distribution, even with the
admitted nonzero noises. This is only the existing observation/distribution clause; a
complete typed protocol representation or physical-state Markov assertion is not proved. -/
@[clause "03.1"]
theorem result_03_1_live (E : AdmittedExperiment Ω N n T Λ J)
    {Out : Type*} [MeasurableSpace Out] (value : Out) :
    observationDistribution ⟨fun (_ : Ω) ↦ value, measurable_const⟩ E.data.μ =
      Measure.dirac value :=
  result_03_1_live_general E.toNoise value

/-- 03.10: admission-and-adapter: E with all seven foundation inputs. Own conditions:
nonnegative time t, realization z, label i and its observed constructed action hi. Supplied
steps: none. The actual selector qualifies, maximizes over every output and resolves equal
maxima in the fixed order. This numbered live statement covers selection and priority; the
separate contact reference theorem states its strictly-unqualified-release premise. -/
theorem result_03_10_live (E : AdmittedExperiment Ω N n T Λ J)
    (t : ℝ≥0) (z : Ω) (i : Fin N)
    (hi : constructedAction E.data.toPhysicalBrownianData t z = some i) :
    let S := E.data.toPhysicalBrownianData
    let P := (S.globalData z).realPath t
    let O := fun j ↦ S.reads.output (physicalReadState j P)
    S.reads.outputs i = true ∧ S.reads.actionBar ≤ O i ∧
    (∀ j, S.reads.outputs j = true → O j ≤ O i) ∧
    (∀ j, S.reads.outputs j = true → O j = O i → i ≤ j) :=
  result_03_10_live_general E.toNoise t z i hi

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.7 clause 7; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: none beyond the displayed quantifiers.
Supplied step: none. Conclusion: (i) for any convergent held comparison path
with limit L and continuous read, strict qualification of the limit read
(ω<read L) forces qualification at a finite time; (ii) equality does not: the
scalar comparison x̄(t)=h(1-e^{-νt}) with O=x and bar ω=h>0 tends to h, so its
limit read qualifies, yet it stays strictly below h at every finite time. -/
@[clause "03.7" 7]
theorem result_03_7_clause_7 (experiment : AdmittedExperiment Ω N n T Λ J) :
    (∀ (path read : ℝ → ℝ) (L ω : ℝ), Continuous read → Tendsto path atTop (𝓝 L) →
      ω < read L → ∃ t, 0 ≤ t ∧ ω < read (path t)) ∧
    (∀ h : ℝ, 0 < h →
      Tendsto (referenceActivity experiment.data.data.activity.ν h 0) atTop (𝓝 h) ∧
      ∀ t, 0 ≤ t → referenceActivity experiment.data.data.activity.ν h 0 t < h) :=
  result_03_7_clause_7_general experiment.toNoise

/-- 03.7 clause 9; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: finitely many options with constant
targets a and positive qualifying activities h (hh), started from rest; a label
i. Supplied step: none. Conclusion: (i) i acts first at some finite time exactly
when a_i>h_i, h_i/a_i is least among the options with a_j>h_j, and the fixed
order resolves equal least fractions; (ii) for an additive held read
O_j=x_j+c_j with h_j=ω-c_j the limiting read is ω+(a_j-h_j), which ranks the
differences a_j-h_j; (iii) the two orderings differ: with targets 2, 10 and
requirements 1, 6 option 0 acts first while option 1 has the larger a-h. -/
@[clause "03.7" 9]
theorem result_03_7_clause_9 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (a h : Fin M → ℝ) (hh : ∀ j, 0 < h j) (i : Fin M) :
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν (a j) 0) h t i) ↔
      h i < a i ∧ (∀ j, h j < a j → h i / a i ≤ h j / a j) ∧
      (∀ j, h j < a j → h i / a i = h j / a j → i ≤ j)) ∧
    (∀ (c : Fin M → ℝ) (ω : ℝ), (∀ j, h j = ω - c j) → ∀ j,
      Tendsto (fun t ↦ referenceActivity experiment.data.data.activity.ν (a j) 0 t + c j)
        atTop (𝓝 (ω + (a j - h j)))) ∧
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2, 10] j) 0) ![1, 6] t 0) ∧
      ((![2, 10] : Fin 2 → ℝ) 0 - (![1, 6] : Fin 2 → ℝ) 0 <
        (![2, 10] : Fin 2 → ℝ) 1 - (![1, 6] : Fin 2 → ℝ) 1)) :=
  result_03_7_clause_9_general experiment.toNoise a h hh i

/-- 03.12 clause 2; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: finitely many outputs with nonnegative
constant targets a (ha) started from rest, a common read continuous (hc) and
nondecreasing on nonnegative activity (hm), and a bar ω. Supplied step: none.
Conclusion, every branch of (C1): (i) with an empty qualifying set no output is
ever selected; (ii) with a nonempty set whose infimum h is positive, each
output's arrival is ν⁻¹log(a_j/(a_j-h)) when a_j>h and infinite otherwise, and
label i is the first act at time t exactly when a_i>h, a_i is a largest
target, the fixed order wins among equal largest targets and t is i's arrival,
so there is no act when every target is at most h. -/
@[clause "03.12" 2]
theorem result_03_12_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (a : Fin M → ℝ) (read : ℝ → ℝ) (ω : ℝ) (ha : ∀ j, 0 ≤ a j) (hc : Continuous read)
    (hm : MonotoneOn read (Ici 0)) :
    ((¬ Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x}) → ∀ t i, ¬ ScoreFirstAt
      (fun j s ↦ read (referenceActivity experiment.data.data.activity.ν (a j) 0 s)) ω t i) ∧
    (Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x} → 0 < scoreRequirement read ω →
      (∀ j, extendedPassageTime experiment.data.data.activity.ν (a j) 0
          (scoreRequirement read ω) =
        if scoreRequirement read ω < a j then
          ((passageTime experiment.data.data.activity.ν (a j) 0
            (scoreRequirement read ω) : ℝ) : WithTop ℝ) else ⊤) ∧
      ∀ t i, ScoreFirstAt
        (fun j s ↦ read (referenceActivity experiment.data.data.activity.ν (a j) 0 s)) ω t i ↔
        scoreRequirement read ω < a i ∧ (∀ j, a j ≤ a i) ∧ (∀ j, a j = a i → i ≤ j) ∧
        t = passageTime experiment.data.data.activity.ν (a i) 0 (scoreRequirement read ω)) :=
  result_03_12_clause_2_general experiment.toNoise a read ω ha hc hm

/-- 03.19 clause 2 (OC2); ORDER O03. Admission-and-adapter: Ω, T, Λ, J,
experiment (its admitted rate ν). Own conditions: a held option's fixed
nonnegative target a (ha) and start z (hz), its fixed-value read continuous
(hc) and nondecreasing on nonnegative activity (hm), and the bar ω. Supplied
step: none. Conclusion: x̄(t)=a+(z-a)e^{-νt} solves the held equation from z;
the requirement h=inf{x>=0:O(x,v)>=ω} is absent exactly when no nonnegative
activity qualifies, and otherwise an activity x>=0 qualifies exactly when
x>=h; and the arrival (infinite for an absent requirement) is within a deadline
exactly when the held read qualifies at some time up to it. -/
@[clause "03.19" 2]
theorem result_03_19_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    (read : ℝ → ℝ) (ω a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) (hc : Continuous read)
    (hm : MonotoneOn read (Ici 0)) :
    ReferenceEquation experiment.data.data.activity.ν a
      (referenceActivity experiment.data.data.activity.ν a z) ∧
    referenceActivity experiment.data.data.activity.ν a z 0 = z ∧
    (optionalRequirement read ω = none ↔ ∀ x, 0 ≤ x → read x < ω) ∧
    (∀ x, 0 ≤ x → (ω ≤ read x ↔ ∃ h, optionalRequirement read ω = some h ∧ h ≤ x)) ∧
    (∀ t : ℝ, 0 ≤ t → (optionalPassageTime experiment.data.data.activity.ν a z
        (optionalRequirement read ω) ≤ (t : WithTop ℝ) ↔
      ∃ s ∈ Icc 0 t, ω ≤ read (referenceActivity experiment.data.data.activity.ν a z s))) :=
  result_03_19_clause_2_general experiment.toNoise read ω a z ha hz hc hm

/-- 03.19 clause 5; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: finitely many held options with
nonnegative targets a and starts z (ha, hz), fixed-value reads, a bar ω and
optional requirements req (absent for an empty qualifying set) identifying
qualification (hreq); every finite requirement is above its start (hstart) and
no option has a finite fraction: each finite requirement is at or above its
target (hnofinite). Supplied step: none. Conclusion: no option is ever
selected, at any time. -/
@[clause "03.19" 5]
theorem result_03_19_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (a z : Fin M → ℝ) (read : Fin M → ℝ → ℝ) (ω : ℝ) (req : Fin M → Option ℝ)
    (ha : ∀ j, 0 ≤ a j) (hz : ∀ j, 0 ≤ z j)
    (hreq : ∀ j x, 0 ≤ x → (ω ≤ read j x ↔ ∃ h, req j = some h ∧ h ≤ x))
    (hstart : ∀ j h, req j = some h → z j < h)
    (hnofinite : ∀ j h, req j = some h → a j ≤ h) :
    ∀ t i, ¬ ScoreFirstAt
      (fun j s ↦ read j (referenceActivity experiment.data.data.activity.ν (a j) (z j) s))
      ω t i :=
  result_03_19_clause_5_general experiment.toNoise a z read ω req ha hz hreq hstart hnofinite

/-- 03.12 clause 5; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its constant noise matrix; each coordinate's loading is its matrix row).
Own conditions: the fixed positive excursion level b and horizon H that the
fixed bar, targets and writer coefficients determine through (C3)–(C7) (hb,
hH). Supplied step: none. Conclusion: when every loading row is multiplied by
ε>0 with b and H held fixed, the certificate (C8), one minus twice the sum over
coordinates with nonzero loading of exp(-b²/(2G_d²H)) floored at zero, tends to
one as ε→0: a fixed-bar conclusion with learning, residue and both native event
rules retained. -/
@[clause "03.12" 5]
theorem result_03_12_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) {b H : ℝ}
    (hb : 0 < b) (hH : 0 < H) :
    Tendsto (fun ε ↦ excursionCertificate b H
      (fun d ↦ ε * ‖experiment.constant.matrix d‖)) (𝓝[>] 0) (𝓝 1) :=
  by exact excursionCertificate_tendsto_one hb hH _

/-- 03.12 clause 4 (the exact certificate (C8)); ORDER O20. Admission-and-adapter: experiment
(constant noise, its loading rows on independent Brownian sources) from a fixed start s₀ with empty
records. Own conditions, the Claim's (C2)–(C7): every link of s₀ zero (C2, the output set's rows
being all of C); before the first act the run's input is the constant u (the native action search
has recorded nothing earlier); the held targets a_j at u, no focus and the start's links, values and
traces, with the output j* uniquely largest, a_* = a_{j*} > h, every other output at most a_* − γ, 0
< γ ≤ a_*; μ = min(hγ/(2a_* − γ), (a_* − h)/2) and H = ν⁻¹log(a_*/(a_* − h − μ)) (C3); start
activities at most d₀ < h; on the box (C4) (activities in [0,1], traces in [0,R], R ≥ 1 and the
start's traces at most R, links and values within 1 of the start's) the action read qualifies an
output exactly at activity h (the common activity-only read and its threshold) and the attention
read is below its bar (C5); K_W, K_v ≥ 0 bound the absolute II and III drifts there at input u and
every binary focus, with K_W·H, K_v·H ≤ 1/2; L_D ≥ 0 bounds the drive's change in value at input u
and no focus within 1 of the start's value, L_R ≥ 0 the residue's on traces in [0,R], L_ψ ≥ 0 the
transform's on the box's raw inputs at u; trace rates at most λ_* ≥ 0; A₀ = (N L_ψ/σ)H(L_D K_v + L_R
λ_* R + N K_W) and A₁ = 2 + (N L_ψ/σ)(L_D + N) with d₀ + A₀ < μ (C6); 0 < b ≤ g/4 and b ≤ (μ − d₀ −
A₀)/(2A₁) (C7; its 1/4 follows from g < 1); G_c bounding each coordinate's loading row's Euclidean
norm. Supplied step: none; the focus pulse, the box, the corridor and the first act are derived on
the actual run. Conclusion: on an event of probability at least (C8), excursionCertificate b H G =
[1 − 2Σ_{G_c ≠ 0} exp(−b²/(2G_c²H))]₊, the first native action search records j*, at a time at most
H: the largest target acts first. At constant noise this is the corner; on the mind's own noise,
result_03_12_clause_4_state. -/
@[clause "03.12" 4]
theorem result_03_12_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : Fin N → ℝ) (jstar : Fin N) {H : ℝ≥0} {h γ μ d0 KW Kv LD LR Lψ R lam b A0 A1 : ℝ}
    (a : Fin N → ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hW0 : ∀ ℓ k, mindRelation s0.val ℓ k = 0)
    (ha : ∀ j, a j = normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data u 0 s0.val) j)
    (hμ : μ = min (h * γ / (2 * a jstar - γ)) ((a jstar - h) / 2))
    (hH : (H : ℝ) = Real.log (a jstar / (a jstar - h - μ)) /
      experiment.data.toPhysicalBrownianData.data.activity.ν)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) H, (∀ m s i,
      (((experiment.data.toPhysicalBrownianData.globalData z).native H false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalBrownianData.globalData z).input t = u)
    (hout : experiment.data.toPhysicalBrownianData.reads.outputs jstar = true)
    (hstar : h < a jstar) (hγ : 0 < γ) (hγle : γ ≤ a jstar)
    (hgap : ∀ j, j ≠ jstar → experiment.data.toPhysicalBrownianData.reads.outputs j = true →
      a j ≤ a jstar - γ)
    (hx0 : ∀ i, mindActivity s0.val i ≤ d0) (hd0h : d0 < h)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hread : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      (0 ≤ experiment.data.toPhysicalBrownianData.reads.guards false y i ↔
        experiment.data.toPhysicalBrownianData.reads.outputs i = true ∧
          h ≤ mindActivity y.val i))
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalBrownianData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalBrownianData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWH : KW * H ≤ 1 / 2) (hKvH : Kv * H ≤ 1 / 2)
    (hLD : ∀ (ℓ : Fin N) (v : Fin n → T → ℝ), (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.data.drive (u ℓ) 0 v -
        experiment.data.toPhysicalBrownianData.data.drive (u ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (q q' : Fin N → ℝ), InCorridorBox s0.val 1 R 1 1 s →
      InCorridorBox s0.val 1 R 1 1 s' → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data u q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ * H *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hC6 : d0 + A0 < μ) (hb : 0 < b)
    (hbg : b ≤ experiment.data.toPhysicalBrownianData.data.activity.g / 4)
    (hbμ : b ≤ (μ - d0 - A0) / (2 * A1)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b H Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (H : ℝ),
        (((experiment.data.toPhysicalBrownianData.globalData z).native H false).search 0).event =
          some (t, jstar) :=
  largest_first_C8 experiment s0 hstart u jstar a Gd hGd hW0 ha hμ hH hinput hout hstar hγ hγle
    hgap hx0 hd0h hR1 hr0 hread hC5 hKW0 hKv0 hKW hKv hKWH hKvH hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0
    hlam hA0 hA1 hC6 hb hbg hbμ

/-- 03.12 clause 4 (the exact certificate (C8)), on the mind's own noise; ORDER O24 (O23 closed up
to the first act). Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world, square-integrable start, the bridge's truncation radius and input clamp, and each row's
loading bound over the truncation) from a fixed start s₀ with empty records. Own conditions, the
Claim's (C2)–(C7): every link of s₀ zero (C2, the output set's rows being all of C); before the
first act the run's input is the constant u (the native action search has recorded nothing earlier);
the held targets a_j at u, no focus and the start's links, values and traces, with the output j*
uniquely largest, a_* = a_{j*} > h, every other output at most a_* − γ, 0 < γ ≤ a_*; μ =
min(hγ/(2a_* − γ), (a_* − h)/2) and H = ν⁻¹log(a_*/(a_* − h − μ)) (C3); start activities at most d₀
< h; on the box (C4) (activities in [0,1], traces in [0,R], R ≥ 1 and the start's traces at most R,
links and values within 1 of the start's) the action read qualifies an output exactly at activity h
(the common activity-only read and its threshold) and the attention read is below its bar (C5); K_W,
K_v ≥ 0 bound the absolute II and III drifts there at input u and every binary focus, with K_W·H,
K_v·H ≤ 1/2; L_D ≥ 0 bounds the drive's change in value at input u and no focus within 1 of the
start's value, L_R ≥ 0 the residue's on traces in [0,R], L_ψ ≥ 0 the transform's on the box's raw
inputs at u; trace rates at most λ_* ≥ 0; A₀ = (N L_ψ/σ)H(L_D K_v + L_R λ_* R + N K_W) and A₁ = 2 +
(N L_ψ/σ)(L_D + N) with d₀ + A₀ < μ (C6); 0 < b ≤ g/4 and b ≤ (μ − d₀ − A₀)/(2A₁) (C7; its 1/4
follows from g < 1); G_c bounding the Euclidean norm of each coordinate's loading row at every
physical state of the box, the input u and every binary focus (the Claim's box); the horizon within
the experiment's, the box strictly inside the truncation's ball and u within its clamp. Supplied
step: none; the focus pulse, the box, the corridor and the first act are derived on the actual run.
Conclusion: on an event of probability at least (C8), excursionCertificate b H G = [1 − 2Σ_{G_c ≠ 0}
exp(−b²/(2G_c²H))]₊, the first native action search records j*, at a time at most H, and up to that
act the run is the mind's run on its own noise (`OnOwnNoise`: the bridge's state, its noise the
instance's amplitude at its own state, input and focus; each innovation is cut where its loading
exceeds G_c, and the run stays in the box up to the act, so the truncation's exit lies outside the
event, `corridor_own`): the largest target acts first. -/
@[clause "03.12" 4]
theorem result_03_12_clause_4_state (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : Fin N → ℝ) (jstar : Fin N) {H : ℝ≥0} {h γ μ d0 KW Kv LD LR Lψ R lam b A0 A1 : ℝ}
    (a : Fin N → ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hW0 : ∀ ℓ k, mindRelation s0.val ℓ k = 0)
    (ha : ∀ j, a j = normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data u 0 s0.val) j)
    (hμ : μ = min (h * γ / (2 * a jstar - γ)) ((a jstar - h) / 2))
    (hH : (H : ℝ) = Real.log (a jstar / (a jstar - h - μ)) /
      experiment.data.toPhysicalNoiseData.data.activity.ν)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) H, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs jstar = true)
    (hstar : h < a jstar) (hγ : 0 < γ) (hγle : γ ≤ a jstar)
    (hgap : ∀ j, j ≠ jstar → experiment.data.toPhysicalNoiseData.reads.outputs j = true →
      a j ≤ a jstar - γ)
    (hx0 : ∀ i, mindActivity s0.val i ≤ d0) (hd0h : d0 < h)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hread : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      (0 ≤ experiment.data.toPhysicalNoiseData.reads.guards false y i ↔
        experiment.data.toPhysicalNoiseData.reads.outputs i = true ∧
          h ≤ mindActivity y.val i))
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWH : KW * H ≤ 1 / 2) (hKvH : Kv * H ≤ 1 / 2)
    (hLD : ∀ (ℓ : Fin N) (v : Fin n → T → ℝ), (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (q q' : Fin N → ℝ), InCorridorBox s0.val 1 R 1 1 s →
      InCorridorBox s0.val 1 R 1 1 s' → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * H *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hC6 : d0 + A0 < μ) (hb : 0 < b)
    (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (hbμ : b ≤ (μ - d0 - A0) / (2 * A1))
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val 1 R 1 1 x → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hHE : H ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val 1 R 1 1 x → ‖x‖ < experiment.radius)
    (huR : ‖u‖ ≤ experiment.inputBound) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b H Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (H : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search 0).event =
          some (t, jstar) ∧ experiment.OnOwnNoise z t.toNNReal :=
  largest_first_C8_own experiment s0 hstart u jstar a Gd hW0 ha hμ hH hinput hout hstar hγ hγle hgap
    hx0 hd0h hR1 hr0 hread hC5 hKW0 hKv0 hKW hKv hKWH hKvH hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0 hlam hA0
    hA1 hC6 hb hbg hbμ hGd hHE hboxR huR

/-- 03.19 clause 8 (the exact (OC4)); ORDER O20. Admission-and-adapter: experiment (constant noise,
its loading rows on independent Brownian sources) from a fixed start s₀ with empty records. Own
conditions, the Claim's (OC10)–(OC13): a horizon L > 0; start activities z = x(0) at most 1 − g;
before the first act the run's input is the prescribed u(t) (the native action search has recorded
nothing earlier); the held reference x̄ from z equal to the exponential convolution of its own
targets at u, no focus and the start's links, values and traces (those targets integrable on [0,L],
as the reference's equation needs); on the box (OC10) (activities in [0,1], traces in [0,R], R ≥ 1
and the start's traces at most R, links and values within 1 of the start's) the attention read is
below its bar (OC11); K_W, K_v ≥ 0 bound the absolute II and III drifts there over the whole input
range and every binary focus, with K_W·L, K_v·L ≤ 1/2; L_D ≥ 0 bounds the drive's change in value at
each input and no focus within 1 of the start's value, L_R ≥ 0 the residue's on traces in [0,R], L_ψ
≥ 0 the transform's on the box's raw inputs over the input range; trace rates at most λ_* ≥ 0; L_x,
L_v ≥ 0 bound the output read's change in activity on [0,1] and in value within 1 of the start's;
k_* = (L_ψ/σ)Σ|W⁰|, A₀ = (N L_ψ/σ)L(L_D K_v + L_R λ_* R + N K_W), A₁ = 2 + (N L_ψ/σ)(L_D + N), E_x =
(A₀ + A₁b)e^{νk_*L}, E_v = K_v L + b (OC12); the reference winner an output whose reference read
O(x̄(L), v⁰) is at least ω + μ, every other output's at most ω − μ on [0,L], and L_x E_x + L_v E_v <
μ (OC13); 0 < b ≤ g/4 (OC11; its 1/4 follows from g < 1); G_d bounding each coordinate's loading
row's Euclidean norm. Supplied step: none; the focus pulse, the box, the corridor, the read errors
and the first act are derived on the actual run. Conclusion: on an event of probability at least
(OC4), excursionCertificate b L G = [1 − 2Σ_{G_d ≠ 0} exp(−b²/(2G_d²L))]₊, the first native action
search records the reference winner, at a time at most L. At constant noise this is the corner; on
the mind's own noise, result_03_19_clause_8_state. -/
@[clause "03.19" 8]
theorem result_03_19_clause_8 (experiment : AdmittedExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : ℝ → Fin N → ℝ) (win : Fin N) {L : ℝ≥0}
    {μ KW Kv LD LR Lψ R lam b Lx Lv kstar A0 A1 : ℝ}
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hL : 0 < (L : ℝ))
    (hz : ∀ i, mindActivity s0.val i ≤ 1 - experiment.data.toPhysicalBrownianData.data.activity.g)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) L, (∀ m s i,
      (((experiment.data.toPhysicalBrownianData.globalData z).native L false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalBrownianData.globalData z).input t = u t)
    (xb : ℝ → Fin N → ℝ)
    (hTb : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data (u w) 0
        (heldState s0.val (xb w))) i) volume 0 L)
    (hxb : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, xb t i =
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν (mindActivity s0.val i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
          experiment.data.toPhysicalBrownianData.data.activity.g
          (assembledInputs experiment.data.toPhysicalBrownianData.data (u w) 0
            (heldState s0.val (xb w))) i) t)
    (hout : experiment.data.toPhysicalBrownianData.reads.outputs win = true)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalBrownianData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalBrownianData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data (u t) q s
        (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data (u t) q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWL : KW * L ≤ 1 / 2) (hKvL : Kv * L ≤ 1 / 2)
    (hLD : ∀ t ∈ Icc (0 : ℝ) L, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.data.drive (u t ℓ) 0 v -
        experiment.data.toPhysicalBrownianData.data.drive (u t ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s', InCorridorBox s0.val 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s' →
      ∀ t ∈ Icc (0 : ℝ) L, ∀ t' ∈ Icc (0 : ℝ) L, ∀ q q' : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data (u t) q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data (u t') q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data (u t) q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data (u t') q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hO : ∀ i (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x'), x ≤ 1 → x' ≤ 1 →
      ∀ v : Fin n → T → ℝ, (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.reads.output ⟨(x, v), hx⟩ -
        experiment.data.toPhysicalBrownianData.reads.output ⟨(x', mindValue s0.val i), hx'⟩| ≤
        Lx * |x - x'| + Lv * ‖v - mindValue s0.val i‖)
    (hLx0 : 0 ≤ Lx) (hLv0 : 0 ≤ Lv)
    (hwin : ∀ hx : 0 ≤ xb L win, experiment.data.toPhysicalBrownianData.reads.actionBar + μ ≤
      experiment.data.toPhysicalBrownianData.reads.output ⟨(xb L win, mindValue s0.val win), hx⟩)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) L, ∀ j, j ≠ win →
      experiment.data.toPhysicalBrownianData.reads.outputs j = true → ∀ hx : 0 ≤ xb t j,
      experiment.data.toPhysicalBrownianData.reads.output ⟨(xb t j, mindValue s0.val j), hx⟩ ≤
        experiment.data.toPhysicalBrownianData.reads.actionBar - μ)
    (hk : kstar = Lψ / experiment.data.toPhysicalBrownianData.data.activity.σ *
      ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ * L *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hEO : Lx * ((A0 + A1 * b) *
      Real.exp (experiment.data.toPhysicalBrownianData.data.activity.ν * kstar * L)) +
        Lv * (Kv * L + b) < μ)
    (hb : 0 < b) (hbg : b ≤ experiment.data.toPhysicalBrownianData.data.activity.g / 4) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b L Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (L : ℝ),
        (((experiment.data.toPhysicalBrownianData.globalData z).native L false).search 0).event =
          some (t, win) :=
  first_choice_OC4 experiment s0 hstart u win Gd hGd hL hz hinput xb hTb hxb hout hR1 hr0 hC5 hKW0
    hKv0 hKW hKv hKWL hKvL hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0 hlam hO hLx0 hLv0 hwin hrivals hk hA0
    hA1 hEO hb hbg

/-- 03.19 clause 8 (the exact (OC4)), on the mind's own noise; ORDER O24 (O23 closed up to the first
act). Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted
instance whose noise amplitude reads its state, input and focus, C3, with its ground, world,
square-integrable start, the bridge's truncation radius and input clamp, and each row's loading
bound over the truncation) from a fixed start s₀ with empty records. Own conditions, the Claim's
(OC10)–(OC13): a horizon L > 0; start activities z = x(0) at most 1 − g; before the first act the
run's input is the prescribed u(t) (the native action search has recorded nothing earlier); the held
reference x̄ from z equal to the exponential convolution of its own targets at u, no focus and the
start's links, values and traces (those targets integrable on [0,L], as the reference's equation
needs); on the box (OC10) (activities in [0,1], traces in [0,R], R ≥ 1 and the start's traces at
most R, links and values within 1 of the start's) the attention read is below its bar (OC11); K_W,
K_v ≥ 0 bound the absolute II and III drifts there over the whole input range and every binary
focus, with K_W·L, K_v·L ≤ 1/2; L_D ≥ 0 bounds the drive's change in value at each input and no
focus within 1 of the start's value, L_R ≥ 0 the residue's on traces in [0,R], L_ψ ≥ 0 the
transform's on the box's raw inputs over the input range; trace rates at most λ_* ≥ 0; L_x, L_v ≥ 0
bound the output read's change in activity on [0,1] and in value within 1 of the start's; k_* =
(L_ψ/σ)Σ|W⁰|, A₀ = (N L_ψ/σ)L(L_D K_v + L_R λ_* R + N K_W), A₁ = 2 + (N L_ψ/σ)(L_D + N), E_x = (A₀ +
A₁b)e^{νk_*L}, E_v = K_v L + b (OC12); the reference winner an output whose reference read O(x̄(L),
v⁰) is at least ω + μ, every other output's at most ω − μ on [0,L], and L_x E_x + L_v E_v < μ
(OC13); 0 < b ≤ g/4 (OC11; its 1/4 follows from g < 1); G_d bounding the Euclidean norm of each
coordinate's loading row at every physical state of the box, every prescribed input u(t) and every
binary focus (the Claim's box); the horizon within the experiment's, the box strictly inside the
truncation's ball and the inputs within its clamp. Supplied step: none; the focus pulse, the box,
the corridor, the read errors and the first act are derived on the actual run. Conclusion: on an
event of probability at least (OC4), excursionCertificate b L G = [1 − 2Σ_{G_d ≠ 0}
exp(−b²/(2G_d²L))]₊, the first native action search records the reference winner, at a time at most
L, and up to that act the run is the mind's run on its own noise (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus; each innovation is cut where
its loading exceeds G_d, and the run stays in the box up to the act, so the truncation's exit lies
outside the event, `corridor_own`). -/
@[clause "03.19" 8]
theorem result_03_19_clause_8_state (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : ℝ → Fin N → ℝ) (win : Fin N) {L : ℝ≥0}
    {μ KW Kv LD LR Lψ R lam b Lx Lv kstar A0 A1 : ℝ}
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hL : 0 < (L : ℝ))
    (hz : ∀ i, mindActivity s0.val i ≤ 1 - experiment.data.toPhysicalNoiseData.data.activity.g)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) L, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u t)
    (xb : ℝ → Fin N → ℝ)
    (hTb : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
        (heldState s0.val (xb w))) i) volume 0 L)
    (hxb : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (mindActivity s0.val i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
            (heldState s0.val (xb w))) i) t)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs win = true)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWL : KW * L ≤ 1 / 2) (hKvL : Kv * L ≤ 1 / 2)
    (hLD : ∀ t ∈ Icc (0 : ℝ) L, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s', InCorridorBox s0.val 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s' →
      ∀ t ∈ Icc (0 : ℝ) L, ∀ t' ∈ Icc (0 : ℝ) L, ∀ q q' : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hO : ∀ i (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x'), x ≤ 1 → x' ≤ 1 →
      ∀ v : Fin n → T → ℝ, (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.reads.output ⟨(x, v), hx⟩ -
        experiment.data.toPhysicalNoiseData.reads.output ⟨(x', mindValue s0.val i), hx'⟩| ≤
        Lx * |x - x'| + Lv * ‖v - mindValue s0.val i‖)
    (hLx0 : 0 ≤ Lx) (hLv0 : 0 ≤ Lv)
    (hwin : ∀ hx : 0 ≤ xb L win, experiment.data.toPhysicalNoiseData.reads.actionBar + μ ≤
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb L win, mindValue s0.val win), hx⟩)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) L, ∀ j, j ≠ win →
      experiment.data.toPhysicalNoiseData.reads.outputs j = true → ∀ hx : 0 ≤ xb t j,
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb t j, mindValue s0.val j), hx⟩ ≤
        experiment.data.toPhysicalNoiseData.reads.actionBar - μ)
    (hk : kstar = Lψ / experiment.data.toPhysicalNoiseData.data.activity.σ *
      ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * L *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hEO : Lx * ((A0 + A1 * b) *
      Real.exp (experiment.data.toPhysicalNoiseData.data.activity.ν * kstar * L)) +
        Lv * (Kv * L + b) < μ)
    (hb : 0 < b) (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val 1 R 1 1 x → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
        (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u t, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hLE : L ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val 1 R 1 1 x → ‖x‖ < experiment.radius)
    (huR : ∀ t ∈ Icc (0 : ℝ) L, ‖u t‖ ≤ experiment.inputBound) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b L Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (L : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search 0).event =
          some (t, win) ∧ experiment.OnOwnNoise z t.toNNReal :=
  first_choice_OC4_own experiment s0 hstart u win Gd hL hz hinput xb hTb hxb hout hR1 hr0 hC5 hKW0
    hKv0 hKW hKv hKWL hKvL hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0 hlam hO hLx0 hLv0 hwin hrivals hk hA0
    hA1 hEO hb hbg hGd hLE hboxR huR

/-- 03.19 clause 9; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its constant noise matrix rows are the loadings). Own conditions: the fixed
positive excursion level b and horizon L that the margins (OC10)–(OC14)
determine (hb, hL). Supplied step: none. Conclusion: with every nonzero loading
scaled by ε>0 and those margins fixed, the certificate (OC4) tends to one as
ε→0, with both writers and value learning continuing. -/
@[clause "03.19" 9]
theorem result_03_19_clause_9 (experiment : AdmittedExperiment Ω N n T Λ J) {b L : ℝ}
    (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun ε ↦ excursionCertificate b L
      (fun d ↦ ε * ‖experiment.constant.matrix d‖)) (𝓝[>] 0) (𝓝 1) :=
  by exact excursionCertificate_tendsto_one hb hL _

/-- 03.10 clause 4; ORDER O03. Admission-and-adapter: none (the native search
rule of IV/V, as in result_03_10_reference). Own conditions: finitely many
candidates with scores, bar ω, a release at or before the horizon (hr), any
native search on guards score-ω, and a candidate i strictly above the bar at
the release (hq). Supplied step: none. Conclusion: the event is at the release
itself and the selected score is strictly above the bar, an immediate
overshoot; and such a search exists for constant scores ω+1, so the case
occurs. -/
theorem result_03_10_clause_4 {M : ℕ} (score : ℝ → Fin M → ℝ) (ω release H : ℝ)
    (hr : release ≤ H) (search : NativeSearch (fun s j ↦ score s j - ω) score release H)
    (i : Fin M) (hq : ω < score release i) :
    (∃ j, search.event = some (release, j) ∧ ω < score release j) ∧
    Nonempty (NativeSearch (fun (_ : ℝ) (_ : Fin M) ↦ (ω + 1) - ω)
      (fun (_ : ℝ) (_ : Fin M) ↦ ω + 1) release H) := by
  refine ⟨?_, native_search_exists _ _ release H (fun _ ↦ continuousOn_const)⟩
  obtain ⟨s, j, he, hs⟩ := native_qualified_by search ⟨le_rfl, hr⟩ i (by linarith)
  have hsr : s = release := le_antisymm hs (search.attained s j he).1
  subst hsr
  refine ⟨j, he, ?_⟩
  exact lt_of_lt_of_le hq (search.maximal s j he i (by linarith))

/-- 03.10 clause 6; ORDER O03. Admission-and-adapter: none (the native focus
rule of IV). Own conditions: awareness bar α>0 (hα), attention bar ι, horizon
H>=α (hH); one content whose activity is s at time s and whose attention score
stays at ι+1, and any native focus search from release 0 on the joint guard
min(x-α,Y-ι). Supplied step: none. Conclusion: the release is strictly
unqualified, the focus event is at α, where the joint guard is exactly zero
because awareness reaches its bar, while the attention score is ι+1>ι:
awareness can be the binding boundary. -/
theorem result_03_10_clause_6 {α ι H : ℝ} (hα : 0 < α) (hH : α ≤ H)
    (search : NativeSearch (fun s (_ : Fin 1) ↦ min (s - α) ((ι + 1) - ι))
      (fun (_ : ℝ) (_ : Fin 1) ↦ ι + 1) 0 H) :
    min ((0 : ℝ) - α) ((ι + 1) - ι) < 0 ∧ search.event = some (α, 0) ∧
      min (α - α) ((ι + 1) - ι) = 0 ∧ ι < ι + 1 := by
  have hstart : min ((0 : ℝ) - α) ((ι + 1) - ι) < 0 := by
    rw [min_lt_iff]; left; linarith
  refine ⟨hstart, ?_, by simp, by linarith⟩
  obtain ⟨s, j, he, hs⟩ := native_qualified_by search ⟨hα.le, hH⟩ 0 (by simp)
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have hge := (search.attained s 0 he).2.2
  have hsα : α ≤ s := by
    by_contra h
    have : min (s - α) ((ι + 1) - ι) < 0 := by rw [min_lt_iff]; left; linarith
    linarith
  rw [le_antisymm hs hsα] at he
  exact he

/-- 03.7 clause 3 (P2)–(P3); ORDER O09 (repairs O03). Admission-and-adapter: experiment, an
admitted mind with its constant noise, completed Brownian ground, constructed world and
measurable physical start; no reference and no corridor control. Own conditions: a horizon H
(any, H≥0). Supplied step: none. Conclusion, on the constructed run continued from its original
start: (P2) the probability that the run records a first act by H is at least the supremum over
s in [0,H] of the probability that the deadline read qualifies at s (some output read at least
the bar, max_j O(x_j,v_j)≥ω; an empty acting set never qualifies); (P3) the probability of a first
act at some finite time (the global native first action time is finite) is at least the supremum
over all s≥0 of the probability of qualification at s. -/
@[clause "03.7" 3]
theorem result_03_7_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) (H : ℝ≥0) :
    (⨆ s ∈ Icc 0 (H : ℝ), experiment.data.μ {z | ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalBrownianData.globalData z).realPath s) i}) ≤
      experiment.data.μ {z |
        (((experiment.data.toPhysicalBrownianData.globalData z).native H false).search 0).event ≠
          none} ∧
    (⨆ s ∈ Ici (0 : ℝ), experiment.data.μ {z | ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalBrownianData.globalData z).realPath s) i}) ≤
      experiment.data.μ {z | (experiment.data.toPhysicalBrownianData.globalData z).hitTime false 0 <
        ⊤} :=
  result_03_7_clause_3_general experiment.toNoise H

/-- 03.19 clause 14; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment.
Own conditions: a realization z, horizons H<=K (hHK) and the first action p
recorded by H (hfirst). Supplied step: none. Conclusion: continuing the same
admitted record to any later horizon K keeps that first action, time and label,
and it is the run's global first action: waiting after an action cannot change
the first choice. -/
@[clause "03.19" 14]
theorem result_03_19_clause_14 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    {H K : ℝ≥0} (hHK : H ≤ K) {p : ℝ × Fin N}
    (hfirst : (experiment.data.toPhysicalBrownianData.globalData z).finiteEvent H false 0 =
      some p) :
    (experiment.data.toPhysicalBrownianData.globalData z).finiteEvent K false 0 = some p ∧
      (experiment.data.toPhysicalBrownianData.globalData z).event false 0 = some p :=
  result_03_19_clause_14_general experiment.toNoise z hHK hfirst

/-- 03.19 clause 13; ORDER O09 (repairs O03). Admission-and-adapter: Ω, T, Λ, J, experiment (its
admitted rate ν). Own conditions: finitely many held options with values U, starts z, integrable
time-varying targets a_j (hint) and requirements h in [0,∞] (an empty qualifying set is ∞); a
highest-value option H (hU) whose start is at least every rival's (hstart: a common start or a
favourable one), whose target is pointwise at least every rival's (htarget) and whose requirement
is at most every rival's (hneed). Supplied step: none. Conclusion: at every time, any rival's
qualification implies H's; hence every first selection at time t has H qualifying too and comes no
later than H in the fixed order; and with the strictness or tie proviso, every less valuable rival
placed before H in the fixed order qualifying only after H already has (H's strict advantage),
while rivals after H need nothing (priority favourable at the relevant ties), the first
selection, if any, has the highest value: favourable requirement, start and pointwise target
orderings prevent a reversal of the held winner, whatever H's place in the fixed order. -/
@[clause "03.19" 13]
theorem result_03_19_clause_13 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (z : Fin M → ℝ) (a : Fin M → ℝ → ℝ) (h : Fin M → WithTop ℝ) (U : Fin M → ℝ) (Hb : Fin M)
    (hint : ∀ j t, IntervalIntegrable (a j) volume 0 t)
    (hstart : ∀ j, z j ≤ z Hb) (htarget : ∀ j u, 0 ≤ u → a j u ≤ a Hb u)
    (hneed : ∀ j, h Hb ≤ h j) (hU : ∀ j, U j ≤ U Hb) :
    (∀ j t, 0 ≤ t → h j ≤ (heldPath experiment.data.data.activity.ν (z j) (a j) t : WithTop ℝ) →
      h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t : WithTop ℝ)) ∧
    (∀ t i, FirstAtTop (fun j ↦ heldPath experiment.data.data.activity.ν (z j) (a j)) h t i →
      h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t : WithTop ℝ) ∧ i ≤ Hb) ∧
    ((∀ j, U j < U Hb → j < Hb → ∀ t, 0 ≤ t →
        h j ≤ (heldPath experiment.data.data.activity.ν (z j) (a j) t : WithTop ℝ) →
        ∃ t', 0 ≤ t' ∧ t' < t ∧
          h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t' : WithTop ℝ)) →
      ∀ t i, FirstAtTop (fun j ↦ heldPath experiment.data.data.activity.ν (z j) (a j)) h t i →
        U i = U Hb) :=
  result_03_19_clause_13_general experiment.toNoise z a h U Hb hint hstart htarget hneed hU

/-- 03.19 clause 6; ORDER O11 (repairs O09). Admission-and-adapter: Ω, T, Λ, J, experiment (its
admitted rate ν, for the held first choice). Own conditions: finitely many held options with
values U, constant targets a, requirements h in [0,∞] (an empty qualifying set is ∞) and a common
start s strictly below every requirement (hs); a highest-value option H (hU) with a finite
requirement h_H (hHb), reachable (hreach), whose target is at least every rival's (htarget) and
whose requirement is at most every rival's (hneed), with every reachable rival of equal fraction
either after H in the fixed order or of equal value (htie). Supplied step: none. Conclusion: (i)
the held first choice exists and has the highest value; (ii) neither equality nor rest is
necessary, on the source's reference in (OC9)'s completion σ=ν=1, g=1/10: the constant
transformed inputs (5,4,0) of H, L and the primary content, all in one complete pool of 10, give
the normalized targets (2/5,3/10), so 2g+a_H+a_L=9/10<1; the values (1/5,1/10) read by O=x+U at
bar 3/10 give the requirements (1/10,1/5); from the common start 1/20, which is not rest and is
below both requirements, H acts first, at log(7/6), and L's held curve meets its requirement at
log(5/2), later, although both the targets and the requirements differ. -/
@[clause "03.19" 6]
theorem result_03_19_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (U a : Fin M → ℝ) (h : Fin M → WithTop ℝ) (s : ℝ) (Hb : Fin M) (hH : ℝ)
    (hHb : h Hb = hH) (hs : ∀ j, (s : WithTop ℝ) < h j)
    (hU : ∀ j, U j ≤ U Hb) (hreach : hH < a Hb)
    (htarget : ∀ j, a j ≤ a Hb) (hneed : ∀ j, h Hb ≤ h j)
    (htie : ∀ j (r : ℝ), h j = r → r < a j → climbFraction (a j) s r = climbFraction (a Hb) s hH →
      Hb ≤ j ∨ U j = U Hb) :
    (∃ i t, FirstAtTop (fun j ↦ referenceActivity experiment.data.data.activity.ν (a j) s) h t i ∧
      ∀ j, U j ≤ U i) ∧
    (normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 0 = 2/5 ∧
      normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 1 = 3/10 ∧
      2 * (1/10 : ℝ) + 2/5 + 3/10 < 1 ∧
      FirstAt (fun j : Fin 2 ↦ referenceActivity 1
          (normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) j.castSucc) (1/20))
        (fun j : Fin 2 ↦ 3/10 - ![1/5, 1/10] j) (Real.log (7/6)) 0 ∧
      referenceActivity 1 (3/10) (1/20) (Real.log (5/2)) = 3/10 - 1/10 ∧
      Real.log (7/6) < Real.log (5/2)) :=
  result_03_19_clause_6_general experiment.toNoise U a h s Hb hH hHb hs hU hreach htarget hneed
    htie

/-- 03.19 clause 7 (OC1)–(OC3) §2; ORDER O09 (repairs O03). Admission-and-adapter: none (reads
and drives of the held comparison). Own conditions: two options' fixed-value reads OH, Oj and a
bar ω; the highest-value option's read at least the rival's at every nonnegative activity
(hscore). Supplied step: none. Conclusion: (i) scores ordered by value at every activity order
the requirements in [0,∞]: the highest-value option's requirement is at most the rival's, an
empty qualifying set (requirement ∞) included; (ii) coordinatewise monotonicity of O does not
supply this: the read x+v₁+v₂, monotone in each coordinate, with weights (1,-1) gives value 0 to
(0,0) and -1 to (0,1), yet requirements 2 and 1 at bar 2; (iii) magnitude monotonicity of D does
not order complete inputs by signed value: the drive D(u,q,v)=(u+q)(1+min(|v|,1)) of one scalar
value element meets every drive condition of the admission (Lipschitz on bounded parts of its
domain, nonnegative, nondecreasing in input, raised by attention, nondecreasing in value
magnitude, bounded along each value coordinate, zero at zero input without attention), yet the
more negative value -1/2 gets the larger drive than the value 1/4 at every positive input. -/
@[clause "03.19" 7]
theorem result_03_19_clause_7 (OH Oj : ℝ → ℝ) (ω : ℝ) (hscore : ∀ x, 0 ≤ x → Oj x ≤ OH x) :
    requirementTop OH ω ≤ requirementTop Oj ω ∧
    (let O := fun (x : ℝ) (v : Fin 2 → ℝ) ↦ x + v 0 + v 1
     let U := fun (v : Fin 2 → ℝ) ↦ v 0 - v 1
     (∀ x, Monotone (O x)) ∧ U ![0, 1] < U ![0, 0] ∧
       scoreRequirement (fun x ↦ O x ![0, 1]) 2 < scoreRequirement (fun x ↦ O x ![0, 0]) 2) ∧
    ((LipschitzOnBalls (fun z : ℝ × ℝ × (Fin 1 → Unit → ℝ) ↦ signedValueDrive z.1 z.2.1 z.2.2)
        {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} ∧
      (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v, 0 ≤ signedValueDrive u q v) ∧
      (∀ q ∈ ({0,1} : Set ℝ), ∀ v, MonotoneOn (fun u ↦ signedValueDrive u q v) (Ici 0)) ∧
      (∀ u, 0 ≤ u → ∀ v, signedValueDrive u 0 v < signedValueDrive u 1 v) ∧
      (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
        (∀ b t, |v b t| ≤ |w b t|) → signedValueDrive u q v ≤ signedValueDrive u q w) ∧
      (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v b t,
        ∃ K : ℝ, ∀ r : ℝ,
          |signedValueDrive u q (Function.update v b (Function.update (v b) t r))| ≤ K) ∧
      (∀ v, signedValueDrive 0 0 v = 0)) ∧
      (-1/2 : ℝ) < 1/4 ∧ ∀ u q : ℝ, 0 < u + q →
        signedValueDrive u q (fun _ _ ↦ 1/4) < signedValueDrive u q (fun _ _ ↦ -1/2)) := by
  refine ⟨requirementTop_mono hscore, ?_, signedValueDrive_admissible, by norm_num,
    fun u q huq ↦ ?_⟩
  · intro O U
    have req (c : ℝ) : scoreRequirement (fun x ↦ x + c) 2 = max 0 (2 - c) := by
      unfold scoreRequirement
      have hmem : max 0 (2 - c) ∈ {x : ℝ | 0 ≤ x ∧ 2 ≤ x + c} :=
        ⟨le_max_left _ _, by have := le_max_right 0 (2 - c); linarith⟩
      apply le_antisymm
      · exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hmem
      · apply le_csInf ⟨_, hmem⟩
        intro x hx
        exact max_le hx.1 (by linarith [hx.2])
    refine ⟨fun x v w hvw ↦ ?_, by simp [U], ?_⟩
    · simp only [O]
      linarith [hvw 0, hvw 1]
    · have e1 : (fun x ↦ O x ![0, 1]) = fun x ↦ x + 1 := by
        funext x; simp [O]
      have e0 : (fun x ↦ O x ![0, 0]) = fun x ↦ x + 0 := by
        funext x; simp [O]
      rw [e1, e0, req, req]
      norm_num
  · simp only [signedValueDrive]
    norm_num
    nlinarith

/-- 03.7 clause 10; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: a content of the held comparison with
start 0<=x0 (hx0) at or below the initial value of its target path a (hstart),
the target nondecreasing on [0,∞) (ha) and bounded by B (hB). Supplied step:
none. Conclusion: (i) the held activity is nondecreasing on [0,∞); (ii) it
stays at or below the target; (iii) it converges, to a limit above every value;
(iv) under a continuous read nondecreasing on nonnegative activity, if the
limit read is strictly below ω the content qualifies at no finite time; (v)
qualification is not selection: from rest with targets 2, 2 and requirements
1, 3/2 option 1 qualifies at a finite time but option 0 is the first act. -/
@[clause "03.7" 10]
theorem result_03_7_clause_10 (experiment : AdmittedExperiment Ω N n T Λ J)
    (x0 B : ℝ) (a : ℝ → ℝ) (hx0 : 0 ≤ x0) (hstart : x0 ≤ a 0) (ha : MonotoneOn a (Ici 0))
    (hB : ∀ u, 0 ≤ u → a u ≤ B) :
    MonotoneOn (heldPath experiment.data.data.activity.ν x0 a) (Ici 0) ∧
    (∀ t, 0 ≤ t → heldPath experiment.data.data.activity.ν x0 a t ≤ a t) ∧
    (∃ L, Tendsto (heldPath experiment.data.data.activity.ν x0 a) atTop (𝓝 L) ∧
      ∀ t, 0 ≤ t → heldPath experiment.data.data.activity.ν x0 a t ≤ L) ∧
    (∀ (read : ℝ → ℝ) (ω L : ℝ), MonotoneOn read (Ici 0) →
      Tendsto (heldPath experiment.data.data.activity.ν x0 a) atTop (𝓝 L) → read L < ω →
      ∀ t, 0 ≤ t → read (heldPath experiment.data.data.activity.ν x0 a t) < ω) ∧
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2, 2] j) 0) ![1, 3/2] t 0) ∧
      ∃ t1, 0 ≤ t1 ∧ (3/2 : ℝ) ≤ referenceActivity experiment.data.data.activity.ν 2 0 t1) :=
  result_03_7_clause_10_general experiment.toNoise x0 B a hx0 hstart ha hB

/-- 03.7 clause 11 (noisy separating families); ORDER O18. Admission-and-adapter: a completed
Brownian ground G of eight sources; nothing else. The family built from data and admitted by
decided checks (`separatingRun`, `Example/SeparatingCertificate`): two contents, 0 and 1; ψ = [z]₊,
σ = ν = 1, g = 1/20, R = 0, β = 1/2, writing gain 10⁻³, value rate 1/10, O = x for both outputs
with bar ω = 1/10, attention unreachable; both start at activity and trace 1/20, every relation
and value zero; input (1, 1/3) on [0,1/4), (0, 1/7) on [1/4,5/8), (0, 1/3) on [5/8,9/8]; run at
every noise size e > 0, each of the eight independent innovations entering one coordinate with
amplitude e. One family exhibits both differences the Claim's two families certify. Supplied
step: none. Conclusion: for every e > 0 the run's noise amplitude is e times the loading, its
drift the data's own at every e, with writing coefficients fixed and positive (β = 1/2, gain
10⁻³); on an event of probability at least 1 − 16exp(−b²/(2e²H)), H = 9/8 and the fixed b =
8·separatingNoise (the size at which the held corridor's error is 10⁻⁵): at every horizon from
1/4 to 9/8 the first native action search records content 0, by 1/4; at the deadline 5/8 every
output's read is below the bar, so the event {T ≤ 5/8, G(5/8) < 0} on the right of (P2) holds;
and at the deadline 9/8 content 1's read is at or above the bar and above content 0's, so the
deadline's label differs from the first act's. That bound tends to one as e tends to zero. -/
@[clause "03.7" 11]
theorem result_03_7_clause_11 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∀ {e : ℝ} (he : 0 < e),
      let S := (separatingRun he G hG).data.toPhysicalBrownianData
      (∀ z, (separatingRun he G hG).mind.amplitude z =
        fun c j ↦ e * (separatingRational.loading c j : ℝ)) ∧
      S.data = separatingRational.drift separatingRational_admissible ∧
      S.data.β = 1/2 ∧ (∀ r, S.data.gain r = 1/1000) ∧
      ∃ good : Set Ω, MeasurableSet good ∧
        1 - 16 * Real.exp (-(8 * separatingNoise) ^ 2 / (2 * e ^ 2 * (9/8))) ≤ G.μ.real good ∧
        ∀ z ∈ good,
          (∀ Hn ∈ Icc (1/4 : ℝ) (9/8), ∃ t ≤ (1/4 : ℝ),
            (((S.globalData z).native Hn false).search 0).event = some (t, 0)) ∧
          (∀ j, S.reads.guards false ((S.globalData z).realPath (5/8)) j < 0) ∧
          0 ≤ S.reads.guards false ((S.globalData z).realPath (9/8)) 1 ∧
          S.reads.scores false ((S.globalData z).realPath (9/8)) 0 <
            S.reads.scores false ((S.globalData z).realPath (9/8)) 1) ∧
    Tendsto (fun e : ℝ ↦ 1 - 16 * Real.exp (-(8 * separatingNoise) ^ 2 / (2 * e ^ 2 * (9/8))))
      (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun {e} he ↦ ?_,
    RationalMind.eight_source_limit (by have := separatingNoise_pos; positivity) (by norm_num)⟩
  obtain ⟨good, hmeas, hmass, hgood⟩ := separating_event he G hG
  have hF := separating_facts
  have hHe : (separatingRational.horizon separatingRational_wellPosed : ℝ) = 9/8 := by
    change ((separatingRational.breaks separatingRational.schedule.length : ℚ) : ℝ) = _
    rw [hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num
  refine ⟨(separatingRun he G hG).constant.constant, rfl, ?_, fun r ↦ ?_, good, hmeas,
    (RationalMind.eight_source_bound hHe (by norm_num) he).trans hmass, hgood⟩
  · exact (by norm_num : ((1/2 : ℚ) : ℝ) = 1/2)
  · change ((1/1000 : ℚ) : ℝ) + ∑ t, ∑ b, ((0 : ℚ) : ℝ) * min (r t b) ((0 : ℚ) : ℝ) = 1/1000
    simp

/-- 03.10 clause 2 (ties with positive mass); ORDER O18. Admission-and-adapter: a completed
Brownian ground G of eight sources; nothing else. The tied mind built from data and admitted by
decided checks (`tiedExperiment`, `Example/TiedOutputs`): two contents, one value element, one
horizon and one trace rate, both outputs with the same constant action read O = 0 (zero activity
and value weights) and bar ω = 0, positive noise on every relation, activity and value
coordinate. Supplied step: none. Conclusion: with probability one (on every realization and every
horizon), at the first action release both outputs are eligible with equal scores, a tie, and the
first native action search records output 0 there by the fixed order: continuous state noise
does not make ties null, and the fixed priority settles the label without added randomness. -/
theorem result_03_10_clause_2 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    let S := (tiedExperiment G hG).data.toPhysicalBrownianData
    G.μ.real {z | ∀ H : ℝ, 0 ≤ H →
      (∀ j, 0 ≤ S.reads.guards false ((S.globalData z).realPath 0) j) ∧
      (∀ j, S.reads.scores false ((S.globalData z).realPath 0) j =
        S.reads.scores false ((S.globalData z).realPath 0) 0) ∧
      (((S.globalData z).native H false).search 0).event = some (0, 0)} = 1 := by
  intro S
  have : IsProbabilityMeasure G.μ := G.probability
  have he : {z | ∀ H : ℝ, 0 ≤ H →
      (∀ j, 0 ≤ S.reads.guards false ((S.globalData z).realPath 0) j) ∧
      (∀ j, S.reads.scores false ((S.globalData z).realPath 0) j =
        S.reads.scores false ((S.globalData z).realPath 0) 0) ∧
      (((S.globalData z).native H false).search 0).event = some (0, 0)} = univ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
    exact fun H hH ↦ tied_first_action G hG z hH
  rw [he]
  simp

/-- 03.14 clause 1 (the larger-limit route loses); ORDERS O18, O20. Admission-and-adapter: a
completed Brownian ground G of eight sources; nothing else. The chain (D8) built from data and
admitted by decided checks (`routeChainExperiment`, `Example/RouteChainCertificate`): two contents,
the head 0 and the follower 1; ψ = [z]₊, σ = ν = 1, g = 1/20, R = 0, β = 1/2, writing gain 10⁻³, O =
x for both outputs with bar ω = 3/1000, attention unreachable; the head driven by u₀ = 5/6, the
follower fed only through the link W₁₀ = 15/2 (A = 1/5, B = 2/5 in (D8)); eight independent
innovations at the size that makes the held corridor's error 10⁻⁵. The head starts at activity and
trace 1/1000 (the (D8) family's rest raised so the certificate's floor test applies), the follower
at rest. Its own reference is enclosed by a certificate the kernel checks and carried to the actual
run by the corridor; the actual native focus and action records are derived, not supplied. Supplied
step: none. Conclusion: in the held comparison (the chain's links held, drive (5/6, 0), no focus)
the head's target at its activity x is [u₀/(1+u₀+15x/2) − g]₊ and the follower's
[(15x/2)/(1+u₀+15x/2) − g]₊, whatever the follower's own activity; the head's target meets its
activity only at A = 1/5, where the follower's target is B = 2/5: the follower's held limit is the
larger. The held flow converges to these limits (ORDER O20): ν = 1, and from every nonnegative start
(a, c), at rest included, the head's held activity x₀ (the global solution of x₀' =
[u₀/(1+u₀+15x₀/2) − g]₊ − x₀) and the follower's x₁ (of x₁' = [(15x₀/2)/(1+u₀+15x₀/2) − g]₊ − x₁)
start at a and c, stay nonnegative, solve those equations at every positive time and converge to A =
1/5 and B = 2/5: the follower's held limiting activity is the larger. Yet on an event of probability
at least 99/100 of the actual run, which starts with those links and holds that drive with no focus
pulse, the first native action search records the head, by H = 3/128: the content reached through
the other loses the first act. -/
@[clause "03.14" 1]
theorem result_03_14_clause_1 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    let S := (routeChainExperiment G hG).data.toPhysicalBrownianData
    (∀ s : MindState (Fin 2) 1 (Fin 1) (Fin 1),
      (∀ i j, mindRelation s i j = if i = 1 ∧ j = 0 then 15/2 else 0) → 0 ≤ mindActivity s 0 →
      normalizedTarget S.data.activity.σ S.data.activity.g
          (assembledInputs S.data (fun i ↦ (chainDriveQ i : ℝ)) 0 s) 0 =
        max ((5/6) / (1 + 5/6 + 15/2 * mindActivity s 0) - 1/20) 0 ∧
      normalizedTarget S.data.activity.σ S.data.activity.g
          (assembledInputs S.data (fun i ↦ (chainDriveQ i : ℝ)) 0 s) 1 =
        max (15/2 * mindActivity s 0 / (1 + 5/6 + 15/2 * mindActivity s 0) - 1/20) 0) ∧
    (∀ x : ℝ, 0 ≤ x → (max ((5/6) / (1 + 5/6 + 15/2 * x) - 1/20) 0 = x ↔ x = 1/5)) ∧
    max (15/2 * (1/5) / (1 + 5/6 + 15/2 * (1/5)) - 1/20) 0 = (2/5 : ℝ) ∧
    S.data.activity.ν = 1 ∧
    (∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      let x₀ := globalPath chainHeadField_lipschitz a
      let x₁ := chainFollowPath a c
      x₀ 0 = a ∧ x₁ 0 = c ∧ (∀ t, 0 ≤ t → 0 ≤ x₀ t ∧ 0 ≤ x₁ t) ∧
      (∀ t, 0 < t →
        HasDerivAt x₀ (max ((5/6) / (1 + 5/6 + 15/2 * x₀ t) - 1/20) 0 - x₀ t) t ∧
        HasDerivAt x₁ (max (15/2 * x₀ t / (1 + 5/6 + 15/2 * x₀ t) - 1/20) 0 - x₁ t) t) ∧
      Tendsto x₀ atTop (𝓝 (1/5)) ∧ Tendsto x₁ atTop (𝓝 (2/5))) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = if i = 1 ∧ j = 0 then 15/2 else 0) ∧
      mindActivity ((S.globalData z).state 0) = ![1/1000, 0] ∧
      (∀ t ∈ Ico (0 : ℝ) (3/128), (S.globalData z).input t = (fun i ↦ (chainDriveQ i : ℝ)) ∧
        (S.globalData z).pulse t = 0) ∧
      ∃ t ≤ (3/128 : ℝ), (((S.globalData z).native (3/128) false).search 0).event = some (t, 0) :=
  ⟨fun s hW hx ↦ routeChain_targets s hW hx, fun _ hx ↦ routeChain_head_root hx,
    by norm_num, by
      change (routeChainRational.drift routeChainRational_admissible).activity.ν = 1
      simp [RationalMind.drift, RationalMind.toInstance, EquationInstance.drift,
        routeChainRational],
    fun _ _ ha hc ↦ chain_held_flow ha hc, routeChain_first_act G hG⟩

/-- 03.14 clause 5 (the fixed-positive-writer family, (D5)); ORDER O18. Admission-and-adapter: a
completed Brownian ground G of eight sources; nothing else. The family: the chain of clause 1
(`routeChainRun`, `Example/RouteChainCertificate`), the head 0 of the chain and the follower 1
with the larger held limit, run at every noise size e > 0: each of the eight independent
innovations enters one coordinate with amplitude e. Supplied step: none. Conclusion: for every
e > 0 the run's noise amplitude is e times the loading at every state, while its drift is the
chain's own, the same at every e, with its writing coefficients fixed and positive (β = 1/2, gain
10⁻³); and on an event of probability at least 1 − 2Σ_d exp(−b²/(2G_d²H)) = 1 −
16exp(−b²/(2e²H)), with G_d = e, H = 3/128 and the fixed allowance b = 8·chainNoise (chainNoise
the size at which the held corridor's error is 10⁻⁵), the first native act is the head, by H;
that bound tends to one as e tends to zero. -/
@[clause "03.14" 5]
theorem result_03_14_clause_5 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∀ {e : ℝ} (he : 0 < e),
      let S := (routeChainRun he G hG).data.toPhysicalBrownianData
      (∀ z, (routeChainRun he G hG).mind.amplitude z =
        fun c j ↦ e * (routeChainRational.loading c j : ℝ)) ∧
      S.data = routeChainRational.drift routeChainRational_admissible ∧
      S.data.β = 1/2 ∧ (∀ r, S.data.gain r = 1/1000) ∧
      ∃ good : Set Ω, MeasurableSet good ∧
        1 - 16 * Real.exp (-(8 * chainNoise) ^ 2 / (2 * e ^ 2 * (3/128))) ≤ G.μ.real good ∧
        ∀ z ∈ good, ∃ t ≤ (3/128 : ℝ),
          (((S.globalData z).native (3/128) false).search 0).event = some (t, 0)) ∧
    Tendsto (fun e : ℝ ↦ 1 - 16 * Real.exp (-(8 * chainNoise) ^ 2 / (2 * e ^ 2 * (3/128))))
      (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun {e} he ↦ ?_,
    RationalMind.eight_source_limit (by have := chainNoise_pos; positivity) (by norm_num)⟩
  obtain ⟨good, hmeas, hmass, hgood⟩ := routeChain_act_at he G hG
  refine ⟨(routeChainRun he G hG).constant.constant, rfl, ?_, fun r ↦ ?_, good, hmeas,
    (routeChain_D5 he).trans hmass, fun z hz ↦ (hgood z hz).2.2.2⟩
  · exact (by norm_num : ((1/2 : ℚ) : ℝ) = 1/2)
  · change ((1/1000 : ℚ) : ℝ) + ∑ t, ∑ b, ((0 : ℚ) : ℝ) * min (r t b) ((0 : ℚ) : ℝ) = 1/1000
    simp

/-- 03.10 clause 1; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its constructed run, native schedules and IV/V reads). Own conditions: a time
t, a realization z, a selector c (true focus, false action) and a label i
that selector takes at t (hi). Supplied step: none. Conclusion: in the
selector's actual native schedule some slot k records (t,i) after its release;
every candidate is strictly unqualified from that release until t and i
qualifies at t, so the selection is at the first eligible qualification; i has
the largest current score among the qualifying candidates and wins equal
scores by the fixed order; the next search opens one pause after t. -/
theorem result_03_10_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J)
    (t : ℝ≥0) (z : Ω) (c : Bool) (i : Fin N)
    (hi : nativeContentProcess experiment.data.toPhysicalBrownianData c t z = some i) :
    let G := experiment.data.toPhysicalBrownianData.globalData z
    let R := G.native t c
    ∃ k, (R.search k).event = some ((t : ℝ), i) ∧ R.release k ≤ t ∧
      (∀ s, R.release k ≤ s → s < t → ∀ j, G.reads.guards c (G.realPath s) j < 0) ∧
      0 ≤ G.reads.guards c (G.realPath t) i ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j ≤ G.reads.scores c (G.realPath t) i) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j = G.reads.scores c (G.realPath t) i → i ≤ j) ∧
      R.release (k + 1) = t + experiment.data.toPhysicalBrownianData.pause c :=
  result_03_10_clause_1_general experiment.toNoise t z c i hi

/-- 03.1 clause 6; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its constructed run, native schedules and IV/V reads). Own conditions: a time
t and a realization z. Supplied step: none. Conclusion: both native searches
open at zero; a focus taken at t is an aware content (x>=α) with attention
score Y>=ι, largest among the aware contents, with the fixed order deciding
equal scores, recorded after its release with the next focus search opening
one focus pause ρ later; an action taken at t is an output with O>=ω, largest
among the outputs, with the fixed order deciding equal scores, recorded after
its release with the next action search opening one action pause θ later.
There is no further arming state: the release clocks alone gate the searches. -/
@[clause "03.1" 6]
theorem result_03_1_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J)
    (t : ℝ≥0) (z : Ω) :
    let S := experiment.data.toPhysicalBrownianData
    let G := S.globalData z
    let P := G.realPath t
    let Y := fun j ↦ S.reads.attention (physicalReadState j P)
    let O := fun j ↦ S.reads.output (physicalReadState j P)
    ((G.native t true).release 0 = 0 ∧ (G.native t false).release 0 = 0) ∧
    (∀ i, constructedFocus S t z = some i →
      (S.reads.awarenessBar ≤ mindActivity P.val i ∧ S.reads.attentionBar ≤ Y i ∧
        (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j ≤ Y i) ∧
        (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j = Y i → i ≤ j)) ∧
      ∃ k, ((G.native t true).search k).event = some ((t : ℝ), i) ∧
        (G.native t true).release k ≤ t ∧ (G.native t true).release (k + 1) = t + S.pause true) ∧
    (∀ i, constructedAction S t z = some i →
      (S.reads.outputs i = true ∧ S.reads.actionBar ≤ O i ∧
        (∀ j, S.reads.outputs j = true → O j ≤ O i) ∧
        (∀ j, S.reads.outputs j = true → O j = O i → i ≤ j)) ∧
      ∃ k, ((G.native t false).search k).event = some ((t : ℝ), i) ∧
        (G.native t false).release k ≤ t ∧
          (G.native t false).release (k + 1) = t + S.pause false) :=
  result_03_1_clause_6_general experiment.toNoise t z

/-- 03.2 clause 1; ORDER O03. Admission-and-adapter: none (the native search
rule). Own conditions: one physical score/guard path for finitely many
candidates on [0,H], continuous as a search requires, with candidate i
qualifying throughout (hq); a release delay 0<r<=H (hr, hrH); one search
released at 0 and one released at r on the same path. Supplied step: none.
Conclusion: the same physical path with a different release clock in its
history gives a different passage: the first history acts at time 0, the
second defers through [0,r) and acts at r. Survival up to any time in (0,r)
is 0 for one history and 1 for the other although the settled state is the
same; passage and deferral depend on the complete history. -/
@[clause "03.2" 1]
theorem result_03_2_clause_1 {M : ℕ} (guard score : ℝ → Fin M → ℝ) {H r : ℝ}
    (hr : 0 < r) (hrH : r ≤ H) (i : Fin M) (hq : ∀ s, 0 ≤ guard s i)
    (S0 : NativeSearch guard score 0 H) (Sr : NativeSearch guard score r H) :
    (∃ j, S0.event = some (0, j)) ∧ (∃ j, Sr.event = some (r, j)) := by
  have first (rel : ℝ) (hle : rel ≤ H) (S : NativeSearch guard score rel H) :
      ∃ j, S.event = some (rel, j) := by
    obtain ⟨s, j, he, hs⟩ := native_qualified_by S ⟨le_rfl, hle⟩ i (hq rel)
    exact ⟨j, by rw [le_antisymm hs (S.attained s j he).1] at he; exact he⟩
  exact ⟨first 0 (hr.le.trans hrH) S0, first r hrH Sr⟩

/-- 03.19 clause 10; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, C (an
admitted frozen application). Own conditions: the reference winner (an
eligible output, hout), one nonzero weight array w_{bτ} over every value
element and horizon, the computed output error below μ (herr), the score
margins (OC13) for the winner at the horizon and for every eligible rival
throughout (OC13winner, OC13rivals), and (OC14) for the full weighted value:
the winner's reference full value exceeds every eligible rival's by more than
2(Σ_{b,τ}|w_{bτ}|) times the state error throughout the interval. Supplied
step: none. Conclusion: with probability at least 1-ε the winner is the first
act by the horizon and its actual full signed value U=Σ_τΣ_b w_{bτ}v_b(τ) stays
strictly above every eligible rival's throughout, so in particular until that
first action, while both writers and value learning continue. -/
@[clause "03.19" 10]
theorem result_03_19_clause_10 (C : AdmittedFrozen Ω N n T Λ J) (winner : Fin N)
    (w : Fin n → T → ℝ) {μ : ℝ} (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar + μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar - μ)
    (OC14 : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      2 * (∑ τ, ∑ b, |w b τ|) * C.run.control.error <
        C.run.referenceFullUtility w winner t - C.run.referenceFullUtility w j t) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act 0 winner 0 C.run.horizon ∧
      ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.fullUtility w j z t < C.run.fullUtility w winner z t} :=
  result_03_19_clause_10_general C.toNoise winner w hout herr OC13winner OC13rivals OC14

/-- 03.7 clause 6; ORDER O09 (repairs O03). Admission-and-adapter: experiment, an admitted mind
with its constant noise, completed Brownian ground, constructed world and measurable physical
start; no reference and no corridor control. Own conditions: the actual state distributions
converge weakly to a probability measure π on physical states as t→∞ (hconv), the clause's own
assumption. Supplied step: none. Conclusion: the probability of a first act at some finite time
is at least π of the open set where some output's read strictly exceeds the bar,
max_j O(x_j,v_j)>ω. No limiting distribution is needed for (P1)–(P3); this is the added
weak-limit bound. -/
@[clause "03.7" 6]
theorem result_03_7_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J)
    (π : ProbabilityMeasure (PhysicalState N n T Λ))
    (hconv : Tendsto (actualStateLaw experiment) atTop (𝓝 π)) :
    (π : Measure (PhysicalState N n T Λ)) {s | ∃ i, 0 < experiment.data.reads.guards false s i} ≤
      experiment.data.μ {z | (experiment.data.toPhysicalBrownianData.globalData z).hitTime false 0 <
        ⊤} :=
  result_03_7_clause_6_general experiment.toNoise π hconv

/-- 03.15 clause 2; ORDER O12 (repairs O11). Admission-and-adapter: CI, CN, admitted applications
with continuing-learning references and their corridor controls, for the word and the patch sheet.
Own conditions: the spoken-report outputs (spoken: spoken reports are V acts; every act at another
output is an acquisition act), m+1 items per sheet with their constants (itemsI, itemsN: each
item's correct answer, among the spoken reports (spokenI, spokenN), acquisition bounds d∓,
remaining-pause bounds r∓ with r⁻≥0, answer start bounds z∓, complete target bounds a∓ and read
levels below, above with z⁺<below≤above<a⁻); on every draw of each corridor event, item by item in
reading order, the report phase starts at an onset lying within its acquisition bounds after the
actual preceding report (or the sheet start), every act between that report and the item's slot
is an acquisition act no later than the onset, and the item's window holds from the onset for that
slot (windowsI, windowsN: on the draw's reference the answer's activity at the onset lies in
[z⁻,z⁺] and its complete target in [a⁻,a⁺] through onset+U; its read is below the action bar minus
the score error while its activity is under `below` before onset+L, and at least the bar plus the
error at onset+U once its activity is at `above`; every other output's reference score is below
the bar minus the error through onset+U, and every output's is from the slot's release to the
onset; the remaining pause max{release−onset,0} lies in [r⁻,r⁺]; the window lies in [0,H]); the
two sheets on one measure (sameMeasure); the lab's scored times S_I, S_N, read from each session's
complete record, errors corrected and only uncorrected ones penalized, T(1+2e/n) with T the
completed sheet's elapsed time: almost surely nonnegative, the sheets completing almost surely
(labI, labN), and on a clean record (the (m+1)-th spoken report occurs and the j-th is item j's
answer, so nothing is corrected and nothing penalized) the time of the last spoken report
(cleanI, cleanN); how the lab codes a corrected or uncorrected error is otherwise its own; a
positive separation Δ=Σ(d_I⁻+L_I)−Σ(d_N⁺+U_N) with L=max{r⁻,ν⁻¹log((a⁺−z⁺)/(a⁺−below))} and
U=max{r⁺,ν⁻¹log((a⁻−z⁻)/(a⁻−above))} (sourceGap); an integrable S_I (slowIntegrable); a
square-integrable S_N (fastL2) with second moment at most M², M≥0 (hM, secondMoment); and
M√p<(1−p)Δ, p the sum of the two failure bounds (tailMargin). Supplied step: none; each item's
native report window (S2), its report as the next spoken report after any acquisition acts, the
correctness of every report, the sheet's clean record and its elapsed window (S3) are derived on
the corridor events from these conditions, item after item. Conclusion: the patch sheet's mean
scored time is strictly below the word sheet's. No worked compatible case: no built case has several
contents with chosen targets. -/
@[clause "03.15" 2]
theorem result_03_15_clause_2 (CI CN : AdmittedLearning Ω N n T Λ J) (spoken : Finset (Fin N))
    {m : ℕ} (itemsI itemsN : Fin (m + 1) → SheetItem N)
    (spokenI : ∀ j, (itemsI j).answer ∈ spoken) (spokenN : ∀ j, (itemsN j).answer ∈ spoken)
    (windowsI : ∀ z ∈ CI.run.good, SheetWindows CI.run spoken itemsI z)
    (windowsN : ∀ z ∈ CN.run.good, SheetWindows CN.run spoken itemsN z)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) (SI SN : Ω → ℝ)
    (labI : ∀ᵐ z ∂CI.run.data.μ, 0 ≤ SI z) (labN : ∀ᵐ z ∂CN.run.data.μ, 0 ≤ SN z)
    (cleanI : ∀ z, CI.run.sheetClean spoken itemsI z → SI z = CI.run.reportTime spoken z m)
    (cleanN : ∀ z, CN.run.sheetClean spoken itemsN z → SN z = CN.run.reportTime spoken z m)
    (sourceGap : 0 < sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
      sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)
    (slowIntegrable : Integrable SI CI.run.data.μ)
    (fastL2 : MemLp SN 2 CI.run.data.μ) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN z ^ 2 ∂CI.run.data.μ) ≤ M ^ 2)
    (tailMargin : M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) <
      (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)) :
    (∫ z, SN z ∂CN.run.data.μ) < ∫ z, SI z ∂CI.run.data.μ :=
  result_03_15_clause_2_general CI.toNoise CN.toNoise spoken itemsI itemsN spokenI spokenN windowsI
    windowsN sameMeasure SI SN labI labN cleanI cleanN sourceGap slowIntegrable fastL2 hM
    secondMoment tailMargin

/-- 03.15 clause 3; ORDER O12 (repairs O11). Admission-and-adapter: CI, CN, admitted applications
with continuing-learning references and their corridor controls, for the word and the patch sheet.
Own conditions: the spoken-report outputs (spoken: spoken reports are V acts; every act at another
output is an acquisition act), m+1 items per sheet with their constants (itemsI, itemsN: each
item's correct answer, among the spoken reports (spokenI, spokenN), acquisition bounds d∓,
remaining-pause bounds r∓ with r⁻≥0, answer start bounds z∓, complete target bounds a∓ and read
levels below, above with z⁺<below≤above<a⁻); on every draw of each corridor event, item by item in
reading order, the report phase starts at an onset lying within its acquisition bounds after the
actual preceding report (or the sheet start), every act between that report and the item's slot
is an acquisition act no later than the onset, and the item's window holds from the onset for that
slot (windowsI, windowsN: on the draw's reference the answer's activity at the onset lies in
[z⁻,z⁺] and its complete target in [a⁻,a⁺] through onset+U; its read is below the action bar minus
the score error while its activity is under `below` before onset+L, and at least the bar plus the
error at onset+U once its activity is at `above`; every other output's reference score is below
the bar minus the error through onset+U, and every output's is from the slot's release to the
onset; the remaining pause max{release−onset,0} lies in [r⁻,r⁺]; the window lies in [0,H]); the
two sheets on one measure (sameMeasure); the lab's scored times S_I, S_N, read from each session's
complete record, errors corrected and only uncorrected ones penalized, T(1+2e/n) with T the
completed sheet's elapsed time: almost surely nonnegative, the sheets completing almost surely
(labI, labN), and on a clean record (the (m+1)-th spoken report occurs and the j-th is item j's
answer, so nothing is corrected and nothing penalized) the time of the last spoken report
(cleanI, cleanN); how the lab codes a corrected or uncorrected error is otherwise its own; a
positive separation Δ=Σ(d_I⁻+L_I)−Σ(d_N⁺+U_N) with L=max{r⁻,ν⁻¹log((a⁺−z⁺)/(a⁺−below))} and
U=max{r⁺,ν⁻¹log((a⁻−z⁻)/(a⁻−above))} (sourceGap); an integrable S_I (slowIntegrable); a
square-integrable S_N (fastL2) with second moment at most M², M≥0 (hM, secondMoment); and
M√p<(1−p)Δ, p the sum of the two failure bounds (tailMargin). Supplied step: none; each item's
native report window (S2), its report as the next spoken report after any acquisition acts, the
correctness of every report, the sheet's clean record and its elapsed window (S3) are derived on
the corridor events from these conditions, item after item. Conclusion: the mean scored times differ
by at least (1−p)Δ−M√p, E S_I−E S_N≥(1−p)Δ−M√p, and this bound is strictly positive. No worked
compatible case: no built case has several contents with chosen targets. -/
@[clause "03.15" 3]
theorem result_03_15_clause_3 (CI CN : AdmittedLearning Ω N n T Λ J) (spoken : Finset (Fin N))
    {m : ℕ} (itemsI itemsN : Fin (m + 1) → SheetItem N)
    (spokenI : ∀ j, (itemsI j).answer ∈ spoken) (spokenN : ∀ j, (itemsN j).answer ∈ spoken)
    (windowsI : ∀ z ∈ CI.run.good, SheetWindows CI.run spoken itemsI z)
    (windowsN : ∀ z ∈ CN.run.good, SheetWindows CN.run spoken itemsN z)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) (SI SN : Ω → ℝ)
    (labI : ∀ᵐ z ∂CI.run.data.μ, 0 ≤ SI z) (labN : ∀ᵐ z ∂CN.run.data.μ, 0 ≤ SN z)
    (cleanI : ∀ z, CI.run.sheetClean spoken itemsI z → SI z = CI.run.reportTime spoken z m)
    (cleanN : ∀ z, CN.run.sheetClean spoken itemsN z → SN z = CN.run.reportTime spoken z m)
    (sourceGap : 0 < sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
      sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)
    (slowIntegrable : Integrable SI CI.run.data.μ)
    (fastL2 : MemLp SN 2 CI.run.data.μ) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN z ^ 2 ∂CI.run.data.μ) ≤ M ^ 2)
    (tailMargin : M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) <
      (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)) :
    (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν) -
        M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) ≤
      (∫ z, SI z ∂CI.run.data.μ) - (∫ z, SN z ∂CN.run.data.μ) ∧
    0 < (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν) -
        M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) :=
  result_03_15_clause_3_general CI.toNoise CN.toNoise spoken itemsI itemsN spokenI spokenN windowsI
    windowsN sameMeasure SI SN labI labN cleanI cleanN sourceGap slowIntegrable fastL2 hM
    secondMoment tailMargin


/-- 03.18 clause 4; ORDER O03; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, CL, CH (admitted frozen applications for the low and high rating groups).
Own conditions: the report slots kL, kH, answers A, B, the two positive
reported groups lowGroup, highGroup, integrable low-group elapsed score
(lowIntegrable), square-integrable high-group score (highL2) with second
moment at most M², M>=0 (hM, secondMoment), a positive separation
Δ=low.lower-high.upper (sourceGap) and M√p<(1-p)Δ with p=p_L+p_H
(tailMargin). Supplied steps: lowGroup.ratingGroupIdentification,
lowGroup.groupFailureBudget, lowGroup.groupLeadRetentionCalibration,
highGroup.ratingGroupIdentification, highGroup.groupFailureBudget,
highGroup.groupLeadRetentionCalibration (the rating-group identification, the
(FR8) failure budget and the retained-lead windows). Conclusion: the
low-minus-high conditional mean rethinking time is at least (1-p)Δ-M√p, which
is strictly positive. -/
@[clause "03.18" 4 if lowGroup.ratingGroupIdentification lowGroup.groupFailureBudget
  lowGroup.groupLeadRetentionCalibration highGroup.ratingGroupIdentification
  highGroup.groupFailureBudget highGroup.groupLeadRetentionCalibration]
theorem result_03_18_clause_4 (CL CH : AdmittedFrozen Ω N n T Λ J) (kL kH : ℕ) (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B) (highGroup : LiveConfidenceGroup CH.run kH A)
    (lowIntegrable : Integrable lowGroup.time lowGroup.law)
    (highL2 : MemLp highGroup.time 2 highGroup.law) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, highGroup.time z ^ 2 ∂highGroup.law) ≤ M ^ 2)
    (sourceGap : 0 < lowGroup.lower - highGroup.upper)
    (tailMargin : M * Real.sqrt (lowGroup.failure + highGroup.failure) <
      (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper)) :
    (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper) -
        M * Real.sqrt (lowGroup.failure + highGroup.failure) ≤
      (∫ z, lowGroup.time z ∂lowGroup.law) - (∫ z, highGroup.time z ∂highGroup.law) ∧
    0 < (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper) -
        M * Real.sqrt (lowGroup.failure + highGroup.failure) :=
  result_03_18_clause_4_general CL.toNoise CH.toNoise kL kH A B lowGroup highGroup lowIntegrable
    highL2 hM secondMoment sourceGap tailMargin

/-- 03.14 clause 3; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its rate ν, floor σ, gate g and transform ψ). Own conditions: a held
comparison from rest on finitely many contents with held drive paths e, held
residues R and held relations W; held activities x equal to the convolution of
their held normalized targets (hflow), which are integrable (hint); a slope
bound ψ(z)<=Lψ·z on raw inputs in [0,K] (hL, hψ) with K>=0 bounding every row
sum of positive relations (hK0, hK). Supplied step: none. Conclusion, with
c=LψK/σ and F_m(z)=1-e^{-z}Σ_{k<m}z^k/k!: (i) every content of route depth at
least d obeys 0<=x̄_i(t)<=(1-g)c^dF_{d+1}(νt)<=(1-g)c^d(νt)^{d+1}/(d+1)! for all
t>=0 (D2), positive cycles included since the recursion is on the depth
property; (ii) the bound is only an envelope: a depth-one content whose
positive inputs keep its share at or below the gate, Lψ·Σ_l[W_il]_+<=gσ
(hgate), has exactly zero held activity at all times although its raw input
can be positive. -/
@[clause "03.14" 3]
theorem result_03_14_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (e : Fin M → ℝ → ℝ) (R : Fin M → ℝ) (W : Fin M → Fin M → ℝ) (x : Fin M → ℝ → ℝ)
    {Lψ K : ℝ} (hL : 0 ≤ Lψ) (hK0 : 0 ≤ K) (hK : ∀ i, ∑ l, max (W i l) 0 ≤ K)
    (hψ : ∀ z, 0 ≤ z → z ≤ K → experiment.data.data.transform.ψ z ≤ Lψ * z)
    (hflow : ∀ i t, 0 ≤ t → x i t = heldPath experiment.data.data.activity.ν 0
      (fun s ↦ normalizedTarget experiment.data.data.activity.σ experiment.data.data.activity.g
        (fun k ↦ experiment.data.data.transform.ψ (e k s + R k + ∑ l, W k l * x l s)) i) t)
    (hint : ∀ i t, IntervalIntegrable (fun s ↦ normalizedTarget experiment.data.data.activity.σ
        experiment.data.data.activity.g
        (fun k ↦ experiment.data.data.transform.ψ (e k s + R k + ∑ l, W k l * x l s)) i)
        volume 0 t) :
    (∀ d i, RouteDepth e R W d i → ∀ t, 0 ≤ t →
      0 ≤ x i t ∧
      x i t ≤ (1 - experiment.data.data.activity.g) *
        (Lψ * K / experiment.data.data.activity.σ) ^ d *
          depthFraction (d + 1) (experiment.data.data.activity.ν * t) ∧
      (1 - experiment.data.data.activity.g) * (Lψ * K / experiment.data.data.activity.σ) ^ d *
          depthFraction (d + 1) (experiment.data.data.activity.ν * t) ≤
        (1 - experiment.data.data.activity.g) * (Lψ * K / experiment.data.data.activity.σ) ^ d *
          ((experiment.data.data.activity.ν * t) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) ∧
    (∀ i, RouteDepth e R W 1 i →
      Lψ * ∑ l, max (W i l) 0 ≤ experiment.data.data.activity.g * experiment.data.data.activity.σ →
      ∀ t, 0 ≤ t → x i t = 0) :=
  result_03_14_clause_3_general experiment.toNoise e R W x hL hK0 hK hψ hflow hint

/-- 03.14 clause 4; ORDER O03. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν). Own conditions: a held comparison from rest on finitely
many outputs whose held target paths T_i are right-continuous at the start
(hT), integrable (hint) and nonnegative (hTnn), with initial targets
a_i=T_i(0) at zero activity, some positive (hmaxpos). Supplied step: none.
Conclusion: (i) at every sufficiently small common qualifying activity h>0 the
first selected content has a largest initial target; (ii) for a common
continuous strictly increasing read o, the same holds at every bar ω strictly
above and sufficiently close to the initial read o(0); (iii) for a unique
largest output h*, every sufficiently small h>0 admits H,μ>0 with
x̄_{h*}(H)>=h+μ and x̄_j(t)<=h-μ for every other output and 0<=t<=H (D3). -/
@[clause "03.14" 4]
theorem result_03_14_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    (Tg : Fin M → ℝ → ℝ) (hT : ∀ i, ContinuousWithinAt (Tg i) (Ici 0) 0)
    (hint : ∀ i t, IntervalIntegrable (Tg i) volume 0 t) (hTnn : ∀ i s, 0 ≤ s → 0 ≤ Tg i s)
    (hmaxpos : ∃ i, 0 < Tg i 0) :
    (∃ h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 → ∀ t i,
      FirstAt (fun j ↦ heldPath experiment.data.data.activity.ν 0 (Tg j)) (fun _ ↦ h) t i →
      ∀ j, Tg j 0 ≤ Tg i 0) ∧
    (∀ (o : ℝ → ℝ), Continuous o → StrictMono o → ∃ ω0, o 0 < ω0 ∧ ∀ ω, o 0 < ω → ω < ω0 →
      ∀ t i, ScoreFirstAt (fun j s ↦ o (heldPath experiment.data.data.activity.ν 0 (Tg j) s))
        ω t i → ∀ j, Tg j 0 ≤ Tg i 0) ∧
    (∀ hs : Fin M, (∀ j, j ≠ hs → Tg j 0 < Tg hs 0) → ∃ h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 →
      ∃ H μ, 0 < H ∧ 0 < μ ∧
        h + μ ≤ heldPath experiment.data.data.activity.ν 0 (Tg hs) H ∧
        ∀ j, j ≠ hs → ∀ t ∈ Icc 0 H,
          heldPath experiment.data.data.activity.ν 0 (Tg j) t ≤ h - μ) :=
  result_03_14_clause_4_general experiment.toNoise Tg hT hint hTnn hmaxpos

/-- 03.2 clause 3; ORDER O03. Admission-and-adapter: none (a history kernel of
the stated form; no admitted coefficient enters). Own conditions: a measurable
space of complete histories, a Markov history kernel P and a measurable safe
set B (hB). Supplied step: none. Conclusion: with q_N=Q^N1_B and Qf=1_B·Pf,
the iterates decrease, their limit q=inf_N q_N is measurable, lies in [0,1]
and solves q=1_B·Pq, and every measurable [0,1]-valued solution f=1_B·Pf is at
most q: q is the greatest [0,1] solution. -/
@[clause "03.2" 3]
theorem result_03_2_clause_3 {S : Type*} [MeasurableSpace S] (P : Kernel S S)
    [IsMarkovKernel P] (B : Set S) (hB : MeasurableSet B) :
    Antitone (fun N ↦ (safeStep P B)^[N] (B.indicator 1)) ∧
    Measurable (fun s ↦ ⨅ N, (safeStep P B)^[N] (B.indicator 1) s) ∧
    (∀ s, (⨅ N, (safeStep P B)^[N] (B.indicator 1) s) ≤ 1) ∧
    safeStep P B (fun s ↦ ⨅ N, (safeStep P B)^[N] (B.indicator 1) s) =
      (fun s ↦ ⨅ N, (safeStep P B)^[N] (B.indicator 1) s) ∧
    ∀ f : S → ℝ≥0∞, Measurable f → (∀ s, f s ≤ 1) → safeStep P B f = f →
      ∀ s, f s ≤ ⨅ N, (safeStep P B)^[N] (B.indicator 1) s := by
  set Q := safeStep P B with hQ
  have hmeasQ (f : S → ℝ≥0∞) (hf : Measurable f) : Measurable (Q f) :=
    (hf.lintegral_kernel).indicator hB
  have hmono {f g : S → ℝ≥0∞} (hfg : f ≤ g) : Q f ≤ Q g := by
    intro s
    simp only [hQ, safeStep]
    by_cases hs : s ∈ B
    · simp only [Set.indicator_of_mem hs]; exact lintegral_mono hfg
    · simp [Set.indicator_of_notMem hs]
  have hle1 {f : S → ℝ≥0∞} (hf : ∀ s, f s ≤ 1) : Q f ≤ B.indicator 1 := by
    intro s
    simp only [hQ, safeStep]
    by_cases hs : s ∈ B
    · simp only [Set.indicator_of_mem hs, Pi.one_apply]
      calc ∫⁻ y, f y ∂(P s) ≤ ∫⁻ _, 1 ∂(P s) := lintegral_mono hf
        _ = 1 := by simp
    · simp [Set.indicator_of_notMem hs]
  have hind1 (s : S) : B.indicator (1 : S → ℝ≥0∞) s ≤ 1 := by
    by_cases hs : s ∈ B <;> simp [hs]
  set q := fun N ↦ Q^[N] (B.indicator 1) with hq
  have hqmeas (N : ℕ) : Measurable (q N) := by
    induction N with
    | zero => exact measurable_one.indicator hB
    | succ N ih => simp only [hq, Function.iterate_succ_apply']; exact hmeasQ _ ih
  have hqle (N : ℕ) : ∀ s, q N s ≤ 1 := by
    induction N with
    | zero => exact hind1
    | succ N ih =>
      intro s
      simp only [hq, Function.iterate_succ_apply']
      exact (hle1 ih s).trans (hind1 s)
  have hanti : Antitone q := by
    apply antitone_nat_of_succ_le
    intro N
    induction N with
    | zero => simp only [hq, Function.iterate_zero, id]; exact hle1 hind1
    | succ N ih =>
      simp only [hq, Function.iterate_succ_apply'] at ih ⊢
      exact hmono ih
  have hstep (N : ℕ) (s : S) (hs : s ∈ B) : q (N + 1) s = ∫⁻ y, q N y ∂(P s) := by
    change Q^[N + 1] (B.indicator 1) s = _
    rw [Function.iterate_succ_apply']
    change safeStep P B (q N) s = _
    simp only [safeStep, Set.indicator_of_mem hs]
  have hfix : Q (fun s ↦ ⨅ N, q N s) = fun s ↦ ⨅ N, q N s := by
    funext s
    simp only [hQ, safeStep]
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
      rw [lintegral_iInf (fun N ↦ hqmeas N) hanti (by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (hqle 0)) ?_)
        simp)]
      apply le_antisymm
      · refine le_iInf fun N ↦ ?_
        calc (⨅ N, ∫⁻ y, q N y ∂(P s)) ≤ ∫⁻ y, q N y ∂(P s) := iInf_le _ N
          _ = q (N + 1) s := (hstep N s hs).symm
          _ ≤ q N s := hanti (Nat.le_succ N) s
      · refine le_iInf fun N ↦ ?_
        calc (⨅ N, q N s) ≤ q (N + 1) s := iInf_le _ _
          _ = ∫⁻ y, q N y ∂(P s) := hstep N s hs
    · rw [Set.indicator_of_notMem hs]
      apply le_antisymm bot_le
      exact (iInf_le _ 0).trans (by simp [hq, Set.indicator_of_notMem hs])
  refine ⟨hanti, Measurable.iInf hqmeas, fun s ↦ (iInf_le _ 0).trans (hqle 0 s), hfix, ?_⟩
  intro f _ hf1 hff s
  have hfB : f ≤ B.indicator 1 := by rw [← hff]; exact hle1 hf1
  have hN (N : ℕ) : f ≤ q N := by
    induction N with
    | zero => exact hfB
    | succ N ih =>
      simp only [hq, Function.iterate_succ_apply']
      rw [← hff]
      exact hmono ih
  exact le_iInf fun N ↦ hN N s

/-- 03.2 clause 2; ORDER O03. Admission-and-adapter: none (a history kernel of
the stated form; no admitted coefficient enters). Own conditions: a measurable
space of complete histories, a Markov history kernel P, a measurable safe set B
(hB), a step count N and a start s. Supplied step: none. Conclusion: under the
law of the history chain driven by P from s (its Ionescu–Tulcea finite-horizon
law), the probability that every history up to step N is safe is
q_N(s)=Q^N1_B(s), with Qf=1_B·Pf. -/
@[clause "03.2" 2]
theorem result_03_2_clause_2 {S : Type*} [MeasurableSpace S] (P : Kernel S S)
    [IsMarkovKernel P] {B : Set S} (hB : MeasurableSet B) (N : ℕ) (s : S) :
    Kernel.partialTraj (X := fun _ ↦ S) (chainKernel P) 0 N (fun _ ↦ s)
        {x | ∀ i, x i ∈ B} =
      (safeStep P B)^[N] (B.indicator 1) s := by
  have h := chain_safe_weight P hB N 1 measurable_const s
  have hsafe : MeasurableSet {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B} := by
    have : {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B} = ⋂ i, (fun x ↦ x i) ⁻¹' B := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hB
  rw [← h]
  simp only [Pi.one_apply]
  rw [lintegral_indicator_const hsafe, one_mul]

/-- 03.2 clause 7; ORDER O03. Admission-and-adapter: none (a joint history and
read kernel of the stated form; no admitted coefficient enters). Own
conditions: measurable spaces of histories S and observations O, a Markov joint
transition-and-read kernel K giving the next history and its read together, a
start history s with initial read y0, measurable observation sets A_k (hA) and
a step count N. Supplied step: none. Conclusion: (i) under the law of the
joint chain (Ionescu–Tulcea finite-horizon law), the probability that the
read at every step k<=N lies in A_k is the iterated joint kernel weight
R_N1(s,y0) of the sets {z | z.2 ∈ A_k}, so every finite observation
distribution on rectangles is the iterated joint transition-and-read kernel;
(ii) separate marginal reads do not determine their coupling: two laws of a
pair of fair bits have the same two marginals while one makes them agree surely
and the other disagree surely. -/
@[clause "03.2" 7]
theorem result_03_2_clause_7 {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    (K : Kernel S (S × O)) [IsMarkovKernel K] (s : S) (y0 : O) (A : ℕ → Set O)
    (hA : ∀ k, MeasurableSet (A k)) (N : ℕ) :
    Kernel.partialTraj (X := fun _ ↦ S × O) (chainKernel (K.comap Prod.fst measurable_fst)) 0 N
        (fun _ ↦ (s, y0)) {x | ∀ i, (x i).2 ∈ A i.1} =
      cylinderWeight (K.comap Prod.fst measurable_fst) (fun k ↦ {z | z.2 ∈ A k}) N 1 (s, y0) ∧
    (let agree : Measure (Bool × Bool) :=
        (1/2 : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (true, true))
     let disagree : Measure (Bool × Bool) :=
        (1/2 : ℝ≥0∞) • (Measure.dirac (false, true) + Measure.dirac (true, false))
     agree.map Prod.fst = disagree.map Prod.fst ∧ agree.map Prod.snd = disagree.map Prod.snd ∧
       agree {p | p.1 = p.2} = 1 ∧ disagree {p | p.1 = p.2} = 0) := by
  have hB : ∀ k, MeasurableSet {z : S × O | z.2 ∈ A k} := fun k ↦ measurable_snd (hA k)
  refine ⟨?_, ?_⟩
  · have h := chain_cylinder_weight (K.comap Prod.fst measurable_fst) hB N 1 measurable_const
      (s, y0)
    have hsafe : MeasurableSet
        {x : Π _ : Finset.Iic N, S × O | ∀ i, x i ∈ {z : S × O | z.2 ∈ A i.1}} := by
      have : {x : Π _ : Finset.Iic N, S × O | ∀ i, x i ∈ {z : S × O | z.2 ∈ A i.1}} =
          ⋂ i, (fun x ↦ x i) ⁻¹' {z | z.2 ∈ A i.1} := by ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (hB i.1)
    rw [← h]
    simp only [Pi.one_apply]
    rw [lintegral_indicator_const hsafe, one_mul]
    rfl
  · intro agree disagree
    have hdiag : MeasurableSet {p : Bool × Bool | p.1 = p.2} := by
      exact (Set.toFinite _).measurableSet
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext t ht
      rw [Measure.map_apply measurable_fst ht, Measure.map_apply measurable_fst ht]
      simp only [agree, disagree, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
        Measure.dirac_apply]
      by_cases hf : false ∈ t <;> by_cases htr : true ∈ t <;>
        simp [hf, htr]
    · ext t ht
      rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
      simp only [agree, disagree, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
        Measure.dirac_apply]
      by_cases hf : false ∈ t <;> by_cases htr : true ∈ t <;>
        simp [hf, htr, add_comm]
    · simp only [agree, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
        Measure.dirac_apply' _ hdiag]
      simp only [one_div, mem_ofPred_eq, indicator_of_mem, Pi.one_apply]
      rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · simp only [disagree, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
        Measure.dirac_apply' _ hdiag]
      simp

/-- 03.19 clause 12; ORDER O09 (repairs O03). Admission-and-adapter: Ω, T, Λ, J, experiment (its
admitted rate ν, for the first three comparisons). Own conditions: none beyond the displayed held
comparisons (option 0 is the more valuable H, option 1 the less valuable L unless stated; scores
O=x+U read at bar ω; open search). Supplied step: none. Conclusion, four reversals of the held
winner with the other relevant conditions retained: (i) unordered pushes: values (1/5,1/10) and
bar 3/10 give the favourable requirements (1/10,1/5), yet targets (3/20,2/5) from rest make L act
first; (ii) an unequal start: targets (2/5,3/10) and the same requirements, but L starting at
19/100 acts first; (iii) a score ordering different from the optimizer's: values v_H=(3/10,1/10),
v_L=(1/10,0) with U=v₁-v₂ make H more valuable, the read x+v₁-3v₂ at bar 3/10 gives requirements
(3/10,1/5), and with targets (2/5,3/10) from rest L acts first; (iv) the late route of (OC10a), in
(OC9)'s completion σ=ν=1, g=1/10: the head L with constant input 2/5 and value 0, the follower H
fed only through the learned relation W_HL=6 and of value 1/400, the primary content with zero
input, all in one complete pool, so the held targets are a_L(x)=[(2/5)/(7/5+6x)-1/10]_+ and
a_H(x)=[6x/(7/5+6x)-1/10]_+ of the head's activity x (lateHead, lateFollower: normalized targets
of the inputs (2/5,6x,0)); a head path from rest solving x(τ)=∫₀^τ(a_L(x)-x) (constructed by
inverting its separable clock), (OC10b)'s bounds (1/10)(1-e^{-τ})≤x≤min{1/10,(13/70)(1-e^{-τ})},
the follower's held activity exactly zero through log(10/9); H is more valuable and needs less
activity (1/400<1/200), yet the head qualifies first, at its clock time of 1/200, while the
follower is still at zero; the head converges to 1/10, and the follower's target and activity to
1/5, so the eventual target ordering favours H. -/
@[clause "03.19" 12]
theorem result_03_19_clause_12 (experiment : AdmittedExperiment Ω N n T Λ J) :
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![3/20, 2/5] j) 0) ![1/10, 1/5] t 1) ∧
      (3/10 : ℝ) - 1/5 < 3/10 - 1/10) ∧
    (∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2/5, 3/10] j) (![0, 19/100] j)) ![1/10, 1/5] t 1) ∧
    ((3/10 : ℝ) - 1/10 > 1/10 - 0 ∧
      ((3/10 : ℝ) - ((3/10 : ℝ) - 3 * (1/10)) = 3/10) ∧ ((3/10 : ℝ) - ((1/10 : ℝ) - 3 * 0) = 1/5) ∧
      ∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2/5, 3/10] j) 0) ![3/10, 1/5] t 1) ∧
    ((∀ τ, 0 ≤ τ → lateHeadPath τ =
      ∫ s in (0:ℝ)..τ, (lateHead (lateHeadPath s) - lateHeadPath s)) ∧
    (∀ τ, 0 ≤ τ → (1/10) * (1 - Real.exp (-τ)) ≤ lateHeadPath τ ∧
      lateHeadPath τ ≤ min (1/10) ((13/70) * (1 - Real.exp (-τ)))) ∧
    (∀ t, 0 ≤ t → t ≤ Real.log (10/9) →
      heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s)) t = 0) ∧
    (0 : ℝ) < 1/400 ∧ (1/200 : ℝ) - 1/400 < 1/200 - 0 ∧
    FirstAt ![lateHeadPath, heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))]
      ![1/200 - 0, 1/200 - 1/400] (lateClock (1/200)) 0 ∧
    Tendsto lateHeadPath atTop (𝓝 (1/10)) ∧
    Tendsto (fun τ ↦ lateFollower (lateHeadPath τ)) atTop (𝓝 (1/5)) ∧
    Tendsto (heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))) atTop (𝓝 (1/5))) :=
  result_03_19_clause_12_general experiment.toNoise

end
end MindFormal

namespace MindFormal
noncomputable section
set_option linter.style.longLine false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- 03.18; ORDER L38; clauses 1, 3, 4. P: Ω, N, n, T, Λ, J, their displayed measurable/finiteness instances and E (the existing admitted experiment, ground and native construction). E: Ht, B, P, ratingSlot, delay, past, hprep, hpast, A, rivals, hne, Z, d, d0, dT, e, h, hZ, hout, hparam, htime, hstart, phaseInputs, hphaseInputs, hcoeff, htargetBill, hbudget, hread, hother, family, label, F, hF, lo, hi, hcategory, hpreserve, K, Φ, hΦ, R, futureH, hfutureH, hHt, hPm, εpre, hεpre, hpreFailure, hgroup, hgroupPos, hknown, hlabel, future, Gload, hfuture, hfinish, hallow, hinside, hcap, alternative, hneAlt, fZ, fd, fz, fD0, fDT, aMinus, aPlus, zMinus, zPlus, fe, rminus, rplus, hfZ, hfz, hfpar, hfD, hfout, hfstart, fInputs, hfInputs, hfcoeff, hfbill, hfbudget, hfendpoints, hfreach, hfU, hfrelease, hfrivals, hgap, hcompletion, hmeanL, hmeanH, M, hM, hsecond, htail. The actual rating group is identified from the initial first act and lead; FR8 and retained prompt-relative native windows are derived on the original run. They give the change gap, quantitative uncensored mean bound and strict longer mean. Almost-sure final completion, integrability and the second moment are the entry FR11 conditions. No supplied step. Full parameter readings and scope: Chapters/L38.md. -/
@[clause "03.18" 1 3 4]
theorem result_03_18_own
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) {Ht : ℝ≥0} (B : OwnBox E Ht)
    (P : Set Ω) (ratingSlot : ℕ) (delay : ℝ≥0) (past : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hprep : ∀ ω ∈ P, E.own.data.toPhysicalNoiseData.Good ω ∧ ω ∈ B.stream ∧
      E.nativePromptValue ratingSlot delay ω ≤ Ht ∧ ∀ s ≤ E.nativePromptValue ratingSlot delay ω, ∀ c, |(E.supportHistory ω).driver s c| ≤ past c)
    (hpast : ∀ c, past c ≤ B.allowance c)
    (A : Fin N) (rivals : Finset (Fin N)) (hne : rivals.Nonempty)
    (Z d : Ω → Fin N → ℝ) (d0 dT e : Ω → ℝ) (h : ℝ)
    (hZ : ∀ ω ∈ P, ∀ i, 0 ≤ Z ω i)
    (hout : E.mind.reads.outputs A=true)
    (hparam : ∀ ω ∈ P, 0 ≤ d0 ω ∧ 0 ≤ dT ω ∧ 0 < e ω ∧ e ω < h ∧
      h+e ω < normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A)
    (htime : ∀ ω ∈ P, passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω) ≤ E.nativePromptValue ratingSlot delay ω)
    (hstart : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ i, |mindActivity s0.val i| ≤ d0 ω)
    (phaseInputs : Ω → Set (Fin N → ℝ))
    (hphaseInputs : ∀ ω ∈ P, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc (0 : ℝ) (E.nativePromptValue ratingSlot delay ω), strictPastInput E.world.world t hist ω ∈ phaseInputs ω)
    (hcoeff : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ phaseInputs ω →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-Z ω i| ≤ d ω i)
    (htargetBill : ∀ ω ∈ P, ∀ i,
      comparisonTargetError E.mind.activity.σ (Z ω) (d ω) i ≤ dT ω)
    (hbudget : ∀ ω ∈ P, ∀ i, d0 ω+dT ω+2*past (.inr (.inl i)) ≤ e ω)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val → ∀ i,
      0 ≤ E.mind.reads.guards false s i ↔
        E.mind.reads.outputs i=true ∧ h ≤ mindActivity s.val i)
    (hother : ∀ ω ∈ P, ∀ t ∈ Icc (0 : ℝ) (passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω)),
      ∀ j, j ≠ A → E.mind.reads.outputs j=true →
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) j) 0 t+e ω < h)
    (family : Ω → Bool) (label : Bool → Fin N) 
    (F : ℝ → ℝ) (hF : Monotone F) (lo hi : Bool → ℝ)
    (hcategory : ∀ ω ∈ P,
      let a := normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A
      let b := rivals.sup' hne (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω))
      lo (family ω) ≤ h*(1-b/a)-e ω*(1+b/a) ∧
        h*(1-b/a)+e ω*(1+b/a) ≤ hi (family ω))
    (hpreserve : ∀ ω ∈ P, ∀ t,
      (E.supportHistory ω).event false 0=some (t,A) →
      F (mindActivity ((E.supportHistory ω).state t) A-
        rivals.sup' hne (fun j ↦ mindActivity ((E.supportHistory ω).state t) j)) ∈
          Icc (F (lo (family ω))) (F (hi (family ω))) →
      ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω)))
    {K : Type*} [Fintype K] (Φ : MindState (Fin N) n T Λ → K → ℝ)
    (hΦ : Continuous Φ) (R : ℝ≥0) (futureH : Bool → ℝ≥0)
    (hfutureH : ∀ g, 0 < futureH g) (hHt : Ht ≤ E.horizon)
    (hPm : MeasurableSet P) (εpre : ℝ) (hεpre : 0 ≤ εpre)
    (hpreFailure : E.ground.μ.real Pᶜ ≤ εpre)
    (hgroup : ∀ g, MeasurableSet (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))
    (hgroupPos : ∀ g, 0 < E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))
    (hknown : ∀ g, MeasurableSet[(E.isStoppingTime_nativePrompt ratingSlot delay).measurableSpace]
      (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P))
    (hlabel : Function.Injective label)
    (future Gload : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (hfuture : ∀ g c, 0 < future g c)
    (hfinish : ∀ ω ∈ P, ∀ g, (E.nativePromptValue ratingSlot delay ω)+futureH g ≤ Ht)
    (hallow : ∀ g c, past c+future g c < B.allowance c)
    (hinside : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ‖Φ s‖ < R)
    (hcap : ∀ g, ∀ ω ∈ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      E.nativePrompt ratingSlot delay ω < s →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt ratingSlot delay ω+futureH g →
      ∀ x : PhysicalState N n T Λ, ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (x.val,strictPastInput E.world.world s hist ω,q) c j)^2 ≤ (Gload g c)^2)
    (alternative : Fin N) (hneAlt : alternative ≠ A)
    (fZ fd fz : Ω → Fin N → ℝ) (fD0 fDT : Ω → ℝ)
    (aMinus aPlus zMinus zPlus : Bool → Fin N → ℝ)
    (fe rminus rplus : Bool → ℝ)
    (hfZ : ∀ ω ∈ P, 0 ≤ fZ ω) (hfz : ∀ ω ∈ P, 0 ≤ fz ω)
    (hfpar : ∀ g, 0 < fe g ∧ 0 ≤ rminus g)
    (hfD : ∀ ω ∈ P, 0 ≤ fD0 ω ∧ 0 ≤ fDT ω)
    (hfout : ∀ g : Bool, E.mind.reads.outputs ((if g then A else alternative))=true)
    (hfstart : ∀ ω ∈ P, ∀ i,
      |mindActivity ((E.supportHistory ω).state ((E.nativePromptValue ratingSlot delay ω))) i-fz ω i| ≤ fD0 ω)
    (fInputs : Ω → Set (Fin N → ℝ))
    (hfInputs : ∀ ω ∈ P, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc ((E.nativePromptValue ratingSlot delay ω) : ℝ) ((E.nativePromptValue ratingSlot delay ω)+futureH (family ω) : ℝ≥0),
      strictPastInput E.world.world t hist ω ∈ fInputs ω)
    (hfcoeff : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ fInputs ω →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-fZ ω i| ≤ fd ω i)
    (hfbill : ∀ ω ∈ P, ∀ i,
      comparisonTargetError E.mind.activity.σ (fZ ω) (fd ω) i ≤ fDT ω)
    (hfbudget : ∀ ω ∈ P, ∀ i,
      fD0 ω+fDT ω+2*future (family ω) (.inr (.inl i)) ≤ fe (family ω))
    (hfendpoints : ∀ ω ∈ P, ∀ i,
      aMinus (family ω) i ≤ normalizedTarget E.mind.activity.σ E.mind.activity.g (fZ ω) i ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g (fZ ω) i ≤ aPlus (family ω) i ∧
      zMinus (family ω) i ≤ fz ω i ∧ fz ω i ≤ zPlus (family ω) i ∧
      zPlus (family ω) i < h-fe (family ω))
    (hfreach : ∀ g, h+fe g < aMinus g ((if g then A else alternative)))
    (hfU : ∀ g, (max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g))) ≤ futureH g)
    (hfrelease : ∀ ω ∈ P, ∀ g,
      ((E.nativePromptValue ratingSlot delay ω) : ℝ)+rminus g ≤
        ((E.supportHistory ω).native ((E.nativePromptValue ratingSlot delay ω)+futureH g) false).release (ratingSlot+1) ∧
      ((E.supportHistory ω).native ((E.nativePromptValue ratingSlot delay ω)+futureH g) false).release (ratingSlot+1) ≤
        ((E.nativePromptValue ratingSlot delay ω) : ℝ)+rplus g)
    (hfrivals : ∀ g j, j ≠ (if g then A else alternative) → E.mind.reads.outputs j=true →
      ((max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g))) : WithTop ℝ) < extendedPassageTime E.mind.activity.ν
        (aPlus g j) (zPlus g j) (h-fe g))
    (hgap : 0 < (max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))
    (hcompletion : ∀ g, ∀ᵐ ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})),
      ∃ t i, (E.supportHistory ω).event false (ratingSlot+1)=some (t,i) ∧ ((E.nativePromptValue ratingSlot delay ω) : ℝ) ≤ t)
    (hmeanL : Integrable ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))))
    (hmeanH : MemLp ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) 2 (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))))
    (M : ℝ) (hM : 0 ≤ M)
    (hsecond : (∫ ω, ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω)^2 ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) ≤ M^2)
    (htail : M*Real.sqrt ((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))) <
      (1-((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))))*((max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))) :
    (∀ ω ∈ P, ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω))) ∧
    (∃ good : Bool → Set Ω, (∀ g, MeasurableSet (good g) ∧ good g ⊆ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P ∧
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))).real (good g)ᶜ ≤ (min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future g c) (Gload g c) (futureH g)))) ∧
      ∀ ω ∈ good g, ∃ t ∈ Icc (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rminus g) (passageTime E.mind.activity.ν (aPlus g (if g then A else alternative)) (zPlus g (if g then A else alternative)) (h-fe g)))) (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g)))),
        (E.supportHistory ω).event false (ratingSlot+1)=some (t,(if g then A else alternative))) ∧
      1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) ≤
        (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j}-
          (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} ∧
      (1-((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))))*((max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))-M*Real.sqrt ((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))) ≤
        (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))-
          (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) ∧
      (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) <
        (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))) ∧
      0 < 1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) ∧
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} <
        (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j}) := by
  exact StateExperiment.rethinking_on_own_noise
    (E := E) (Ht := Ht) (B := B) (P := P)
    (ratingSlot := ratingSlot) (delay := delay) (past := past) (hprep := hprep)
    (hpast := hpast) (A := A) (rivals := rivals) (hne := hne)
    (Z := Z) (d := d) (d0 := d0) (dT := dT)
    (e := e) (h := h) (hZ := hZ) (hout := hout)
    (hparam := hparam) (htime := htime) (hstart := hstart) (phaseInputs := phaseInputs)
    (hphaseInputs := hphaseInputs) (hcoeff := hcoeff) (htargetBill := htargetBill) (hbudget := hbudget)
    (hread := hread) (hother := hother) (family := family) (label := label)
    (F := F) (hF := hF) (lo := lo) (hi := hi)
    (hcategory := hcategory) (hpreserve := hpreserve) (K := K) (Φ := Φ)
    (hΦ := hΦ) (R := R) (futureH := futureH) (hfutureH := hfutureH)
    (hHt := hHt) (hPm := hPm) (εpre := εpre) (hεpre := hεpre)
    (hpreFailure := hpreFailure) (hgroup := hgroup) (hgroupPos := hgroupPos) (hknown := hknown)
    (hlabel := hlabel) (future := future) (Gload := Gload) (hfuture := hfuture)
    (hfinish := hfinish) (hallow := hallow) (hinside := hinside) (hcap := hcap)
    (alternative := alternative) (hneAlt := hneAlt) (fZ := fZ) (fd := fd)
    (fz := fz) (fD0 := fD0) (fDT := fDT) (aMinus := aMinus)
    (aPlus := aPlus) (zMinus := zMinus) (zPlus := zPlus) (fe := fe)
    (rminus := rminus) (rplus := rplus) (hfZ := hfZ) (hfz := hfz)
    (hfpar := hfpar) (hfD := hfD) (hfout := hfout) (hfstart := hfstart)
    (fInputs := fInputs) (hfInputs := hfInputs) (hfcoeff := hfcoeff) (hfbill := hfbill)
    (hfbudget := hfbudget) (hfendpoints := hfendpoints) (hfreach := hfreach) (hfU := hfU)
    (hfrelease := hfrelease) (hfrivals := hfrivals) (hgap := hgap) (hcompletion := hcompletion)
    (hmeanL := hmeanL) (hmeanH := hmeanH) (M := M) (hM := hM)
    (hsecond := hsecond) (htail := htail)

end
end MindFormal


/-! L65: one admitted mechanism, native source counterpairs and complete finite noise bills.
All numbered tags below are candidates for independent reading. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory InspectionTiming
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.21.1, .2, .24 (SF1 paragraphs 1–3, 7–8): the fixed admitted SF1.17 mind,
its identical complete initial state, the independently declared aspiration/order/value
maximum and the two original native choice histories. Only presentation times change.
On a measurable event of mass at least 1−56 exp(−2500), native focus fires in its printed
window, no second focus occurs before two, the specified native act occurs after focus,
current values retain their unique maximum, and the act supplies its label-dependent
return. P: the completed original Brownian ground. All functions, parameters, starts,
coefficient bounds, all-mode writing bills, reflection error and strict score/focus
margins are constructed; no actual bound, winner, probability or U is assumed. -/
@[clause "03.21" 1 2 24]
theorem result_03_21_choice_pictures_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission mind ∧
      (experiment B hB true).mind=(experiment B hB false).mind ∧
      (experiment B hB true).start=(experiment B hB false).start ∧
      aspiration≤(utility 1:ℝ) ∧ (utility 0:ℝ)<aspiration ∧
      (∀ i : Fin 4, i.val<3 → i≠2 → (utility i:ℝ)<(utility 2:ℝ)) ∧
      (1:Fin 4)≠2 ∧ 0<1-56*Real.exp (-2500) ∧
      ∀ sequential : Bool,
        ∃ good : Set Ω, MeasurableSet good ∧ 1-56*Real.exp (-2500)≤B.μ.real good ∧
      ∀ ω∈good,
        (∃ tf i, focusLower sequential<tf ∧ tf≤focusUpper sequential ∧
          ((((experiment B hB sequential).supportHistory ω).native 2 true).search 0).event=
            some (tf,i) ∧ (if sequential then i=0 else i.val<3)) ∧
        (∀ k : ℕ, 1≤k →
          ((((experiment B hB sequential).supportHistory ω).native 2 true).search k).event=none) ∧
        (∃ ta∈Icc (0:ℝ) 2,
          ((((experiment B hB sequential).supportHistory ω).native 2 false).search 0).event=
            some (ta,winner sequential) ∧
          3/10<ta ∧ (sequential=true → 11/10<ta) ∧
          (∀ i : Fin 4, i.val<3 → i≠2 →
            mindValue (((experiment B hB sequential).supportHistory ω).state ta) i 0 ()-
              mindValue (((experiment B hB sequential).supportHistory ω).state ta) i 1 ()<
            mindValue (((experiment B hB sequential).supportHistory ω).state ta) 2 0 ()-
              mindValue (((experiment B hB sequential).supportHistory ω).state ta) 2 1 ()) ∧
          ∀ t∈Ioc ta 2, ((experiment B hB sequential).supportHistory ω).input t=
            returnVector (.inl (winner sequential))) := by
  refine ⟨admission,(same_mechanism B hB).1,(same_mechanism B hB).2,
    aspiration_between.2.le,aspiration_between.1,unique_maximizer,by decide,?_,
    complete_event B hB⟩
  have he := Real.add_one_le_exp (2500:ℝ)
  have h : 56*Real.exp (-(2500:ℝ))<1 := by
    rw [Real.exp_neg,mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

/-- 03.21.25 (SF1.17–18): each specified first native label in the original
StateExperiment has probability at least 1−56 exp(−2500). P: the completed
Brownian ground and the selected presentation stream. The 28 constant positive
loadings are admitted existential primitives; the entire writer/stream/noise
bill and native record identification are proved, without supplied steps. -/
@[clause "03.21" 25]
theorem result_03_21_probability_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (sequential : Bool) :
    1-56*Real.exp (-2500)≤B.μ.real
      {ω | ((experiment B hB sequential).supportRecord 2 false 0 ω).2=
        Sum.inl (winner sequential)} :=
  native_winner_probability B hB sequential

/-- 03.21.10, .12 (Boundary, SF1 paragraphs 2–3): two separate unequal-start
counterpairs, for sequential presentation and native attention. The declared quality,
inspection length and received offers match inside each pair; both starts are strictly
unqualified for V. The different inherited activities produce opposite held classifiers
and opposite finite native inspection outcomes on positive-probability events. Both
runs fire their actual first focus and respect its release. P: completed Brownian
ground; the two Boolean indices select fully constructed source cases. Holds occur
only in the named inspection comparison. Every actual writer and return is retained. -/
@[clause "03.21" 10 12]
theorem result_03_21_calibration_counterpairs_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission mind ∧ ∀ attention : Bool,
      Calibration.cutoff attention true<Calibration.quality 0 ∧
      Calibration.quality 0<Calibration.cutoff attention false ∧
      (¬∃ a : ℝ, ∀ accepted : Bool, (a≤Calibration.quality 0 ↔ accepted=true)) ∧
      ∀ accepted : Bool, ∃ good : Set Ω, MeasurableSet good ∧ 0<B.μ.real good ∧
      1-56*Real.exp (-25000)≤B.μ.real good ∧
      ∀ ω∈good,
        (∀ i, ((Calibration.experiment B hB attention accepted).supportHistory ω).reads.guards false
          (((Calibration.experiment B hB attention accepted).supportHistory ω).realPath 0) i<0) ∧
        ((((Calibration.experiment B hB attention accepted).supportHistory ω).native (1/5)
          true).search 0).event=
          some (0,0) ∧
        (∀ k : ℕ, 1≤k →
          ((((Calibration.experiment B hB attention accepted).supportHistory ω).native (1/5)
            true).search k).event=none) ∧
        (if accepted then ∃ t∈Ioc (0:ℝ) (1/5),
          ((((Calibration.experiment B hB attention accepted).supportHistory ω).native (1/5)
            false).search 0).event=
            some (t,0)
        else ((((Calibration.experiment B hB attention accepted).supportHistory ω).native (1/5)
          false).search 0).event=none) := by
  refine ⟨admission,?_⟩
  intro attention
  exact ⟨(Calibration.unequal_cutoffs attention).1,(Calibration.unequal_cutoffs attention).2,
    Calibration.no_common_classifier,Calibration.counterpair B hB attention⟩

/-- 03.21.11, .13 (Boundary and SF1 paragraphs 1–2): separate presentation
and attention pairs on the explicitly allowed initially-qualified branch. V selects
the largest actual eligible score; an unoffered, unattended retained output can win
at zero while native IV selects the inspected content (attention pair) or the primary
content (presentation pair). The control and outside labels, focus events and
almost-sure subsequent native returns are all proved on original experiments. P:
completed Brownian ground; prepared states are constructed source cases. No output
gate, writer, value element, positive innovation or returned input is removed. -/
@[clause "03.21" 11 13]
theorem result_03_21_outside_counterpairs_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission mind ∧ ∀ attention : Bool,
      (presentation true 0 (Outside.actLabel attention true)=0 ∧
        Outside.actLabel attention true≠0 ∧
        Outside.actLabel attention true≠Outside.focusLabel attention) ∧
      ∀ outside : Bool,
      (∀ ω, ((((Outside.experiment B hB attention outside).supportHistory ω).native (1/5)
        true).search 0).event=
        some (0,Outside.focusLabel attention) ∧
        ((((Outside.experiment B hB attention outside).supportHistory ω).native (1/5)
          false).search 0).event=
          some (0,Outside.actLabel attention outside)) ∧
      (∀ᵐ ω ∂B.μ, ∀ t∈Ioc (0:ℝ) (1/5),
        ((Outside.experiment B hB attention outside).supportHistory ω).input t=
          returnVector (.inl (Outside.actLabel attention outside))) :=
  ⟨admission,fun attention ↦ ⟨Outside.outside_is_unconsidered attention,
    Outside.counterpair B hB attention⟩⟩

/-- 03.21.20, .31 (SF1 paragraphs 4–5 and Boundary): both native successful
and unsuccessful searches have separate candidate-credit and competing-context-credit
cases with strictly opposite finite changes of the held value-scale aspiration.
Each case has positive probability, a live native focus and the stated original V
outcome. The source's initially-qualified success branch is retained; failure is
proved throughout the complete finite search. The matched unit probe reads the actual
learned bank, includes every pool content, and holds targets/values only in its named
comparison. P: completed original Brownian ground. Full II/III, both unequal rates,
residue, signed prediction and innovation allowances are proved; no drift sign,
dominance, actual endpoint, winner or probability is supplied. -/
@[clause "03.21" 20 31]
theorem result_03_21_adaptation_counterpairs_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission Credit.mind ∧ ∀ success : Bool,
      ∀ candidate : Bool, ∃ good : Set Ω, MeasurableSet good ∧
      0<B.μ.real good ∧ 1-56*Real.exp (-5000000000)≤B.μ.real good ∧
      ∀ ω∈good,
        ((((Credit.experiment B hB success candidate).supportHistory ω).native (1/100)
          true).search 0).event=
          some (0,3) ∧
        (if success then
          ((((Credit.experiment B hB success candidate).supportHistory ω).native (1/100)
            false).search 0).event=
            some (0,0)
        else
          ((((Credit.experiment B hB success candidate).supportHistory ω).native (1/100)
            false).search 0).event=
            none) ∧
        (if candidate then
          Credit.probeAspiration (((Credit.experiment B hB success candidate).supportHistory
            ω).state (1/100))<
            Credit.probeAspiration (Credit.start success candidate).val
        else
          Credit.probeAspiration (Credit.start success candidate).val<
            Credit.probeAspiration (((Credit.experiment B hB success candidate).supportHistory
              ω).state (1/100))) := ⟨Credit.admission,Credit.counterpair B hB⟩

/-- 03.21.21 (SF1.8, paragraph 5): the constructed successful candidate
receives its actual native return and acquires positive signed value despite full
predictions and all innovations. Its still-positive activity requirement and its
matched-inspection aspiration both strictly decrease. This is a finite positive-
probability counterexample to universal increased selectivity, not pathwise monotone
learning at positive noise. P: completed original Brownian ground; all other data and
finite changes are derived, with native focus, both value kinds/rates and both writers. -/
@[clause "03.21" 21]
theorem result_03_21_reward_eases_L65
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission Credit.mind ∧
    (∃ good : Set Ω, MeasurableSet good ∧ 0<B.μ.real good ∧
      ∀ ω∈good,
        ((((Credit.experiment B hB true true).supportHistory ω).native (1/100) false).search
          0).event=
          some (0,0) ∧
        ((((Credit.experiment B hB true true).supportHistory ω).native (1/100) true).search
          0).event=
          some (0,3) ∧
        (∀ t∈Ioc (0:ℝ) (1/100), ((Credit.experiment B hB true true).supportHistory ω).input t=
          returnVector (.inl 0)) ∧
        0<Credit.activityRequirement (((Credit.experiment B hB true true).supportHistory ω).state
          (1/100)) ∧
        Credit.activityRequirement (((Credit.experiment B hB true true).supportHistory ω).state
          (1/100))<
          Credit.activityRequirement (Credit.start true true).val ∧
        Credit.probeAspiration (((Credit.experiment B hB true true).supportHistory ω).state
          (1/100))<
          Credit.probeAspiration (Credit.start true true).val) :=
            ⟨Credit.admission,Credit.rewarded_candidate B hB⟩

end
end MindFormal

namespace MindFormal

/-- 03.19.11 OC17--19: on the admitted original completed Brownian grounds,
with a positive compact horizon, constant invertible loading εΣ (ε>0), the
source's strictly qualifying separately movable rival corridor and the initial
unique fixed weighted-value maximum H, construct the linear full-state path,
D4 traces, finite-energy inverse control and protected value gap. Derive the
exact positive price p0² exp(-Ef), p0=q(L,r)^d, for the actual first rival label
by the inclusive horizon, with H remaining uniquely best through that act.
H separately has positive chance when its own finite-energy corridor exists.
Also construct the compatible OC18--19 two-output, positive-learning, positive
shared-noise family: original independent unit Gaussian convolutions give the
geometric no-act bound and almost-sure optimizer agreement at a positive finite
native action. The singular shared-loading example is the source's certainty
alternative; no actual event inclusion, finite action, density or probability
is a premise. General accessibility remains conditional on its named strict
corridor; a separate worked numerical accessibility instance is not supplied. -/
@[clause "03.19" 11]
theorem result_03_19_clause_11_L81 {Ω : Type*} [MeasurableSpace Ω]
    {L : NNReal} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (C : AccessibleOutcome.ConstantSetting L Ω N n T Λ) (hL : 0 < L)
    (G : EquationGround Ω SharedNoiseOptimizer.Coord) (hG : CompletedEquationGround G) :
    Certainty.CompleteConclusion C G hG :=
  Certainty.complete C hL G hG

end MindFormal

namespace MindFormal

/-- 03.10.6, WE1; ORDER L453. Admission-and-adapter: an independent Brownian
ground G and its completion hG. The exact epsilon=10^-6 singleton instance,
complete admission, strict-past world returning one before the first native V
and two thereafter, zero physical start, empty released clocks and original
own-noise StateExperiment are constructed in AwarenessBinding. Its three
independent x/W/v diagonal rows are epsilon^2*(1+tanh(z)/4), strictly between
3epsilon^2/4 and 5epsilon^2/4; the trace row is zero. Own conditions and supplied
steps: none. On a measurable event of mass at least
1-6*exp(-8/(25epsilon^2))>0, both complete writers and changing gain remain
active: x,r<1, |W|<3.1epsilon, |v|<2.1epsilon. All native V records defer through
one, deriving the actual returned input one. The reflected activity differs
from (1-exp(-t))/4 by at most16epsilon, without floor clearance. Attention is
already above -1, activity stays below1/10 through1/4, and the first native IV
and actual support record occur in(1/4,1) at x=Y=1/10, with no earlier aware
state. The actual focus pulse is retained in every drive bound; native search
provides release/deferral, maximization and fixed-priority conventions. This is
the complete awareness-binding compatibility case; the older general search
theorem and other03.10 clauses retain their scopes. Boundary: finite first
focus, zero start permitted, no separate02.1.3 non-Markov or19.50.3 assertion. -/
theorem result_03_10_clause_6_WE1_L453 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω AwarenessBinding.Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 6 * Real.exp (-8 / (25 * AwarenessBinding.epsilon^2)) ≤ G.μ.real good ∧
      0 < G.μ.real good ∧ ∀ ω ∈ good, AwarenessBinding.NativeCompatibility G hG ω :=
  AwarenessBinding.native_compatibility_event G hG

end MindFormal
