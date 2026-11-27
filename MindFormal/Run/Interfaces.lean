import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- 02.12: the pathwise equations supplied by the complete stochastic construction,
on its probability-one set, for the ordinary activity-floor domain and empty
initial event records. All functions
are evaluated along the same run. Innovations are supplied Itô integral paths;
this interface neither constructs them nor characterizes Brownian loading, causal
worlds or strong uniqueness. Extra product boundaries need extra signed regulators.
The parameters `J`, `p`, `dp`, `e`, `residue`, `gain`, and `reward` are evaluated
coefficients, with the identities below preventing a dropped pool or writer. -/
structure CompleteRun {Ω B T L : Type*} [MeasurableSpace Ω]
    (N : ℕ) [Fintype B] [Fintype T] [Fintype L]
    (μ : Measure Ω) (ν σ g β α ι ρ ω θ : ℝ)
    (outputs : Fin N → Bool)
    (drive : ℝ → ℝ → (B → T → ℝ) → ℝ) (residueRead : (L → ℝ) → ℝ)
    (gainRead : (T → B → ℝ) → ℝ) (Y O : ℝ → (B → T → ℝ) → ℝ)
    (input pulse : Ω → ℝ → Fin N → ℝ) (η : B → ℝ) (τ : T → ℝ) (traceRate : L → ℝ)
    (ψ : ℝ → ℝ) (c : (L → ℝ) → ℝ) (k : (B → ℝ) → B → ℝ)
    (x : Ω → ℝ → Fin N → ℝ) (W : Ω → ℝ → Fin N → Fin N → ℝ)
    (v : Ω → ℝ → Fin N → B → T → ℝ) (r : Ω → ℝ → Fin N → L → ℝ)
    (e residue J p dp : Ω → ℝ → Fin N → ℝ) (gain : Ω → ℝ → ℝ)
    (reward : Ω → ℝ → B → ℝ)
    (ξx K : Ω → ℝ → Fin N → ℝ) (ξW : Ω → ℝ → Fin N → Fin N → ℝ)
    (ξv : Ω → ℝ → Fin N → B → T → ℝ) : Prop where
  /-- 02.12. DISCHARGED by physicalBrownian_evaluatedCompleteRun and completeRun_constantAmplitude.
  physicalGlobal_input_eq and physicalGlobal_pulse_eq identify the own-history input/pulse on
  every finite horizon; physicalGlobal_coordinate_equation transfers the complete I--III/D4
  integral equations; physicalGlobal_trace_derivative and physicalGlobal_presence_derivative
  hold within Ici 0, including at zero. canonicalPresence_differential reconstructs the actual
  derivative and canonicalPresence_hasFDeriv derives the identity from §2 differentiability.
  canonicalPresence_lipschitz derives gradient regularity from regularity of that actual
  derivative. Both II writers, all residual/pool contributors and the actual minimal push
  remain. Let D be AmplitudeData, S=D.toPhysicalNoiseData, and G_z=S.globalData z.
  EvaluatedCompleteRun binds x,W,v,r to G_z.x/W/v/r, input to the strict-past own-action-
  history read G_z.input, pulse to G_z.pulse, and e/residue/J/p/dp/gain/reward to their
  explicit evaluated definitions. K=G_z.realPush. Innovations are the ORIGINAL constantLoading
  S.matrix S.brownian coordinates at t.toNNReal. gainRead(delta)=S.data.gain(abs(delta)) entry
  by entry; Y/O are physicalReadReal of the supplied physical reads and agree exactly on the
  nonnegative state. These are constructed arrays, not arbitrary separately supplied
  processes. Finite N,n,T,Lambda,J; ActivityParameters with nu,sigma>0 and 0<g<1;
  PresenceIndependentRegularity for the physical primitive reads, beta in [0,1],
  drive/reward/response linear growth and bounded gain; nonnegative trace rates; presence
  differentiable on the nonnegative orthant with its actual within-domain derivative Lipschitz
  on bounded subsets; F0-measurable physical start (nonnegative activity/traces, signed W/v);
  a fixed matrix with zero trace rows; finite supplied IsBrownianReal sources strongly adapted
  to F; every mu-null set in F0; a CausalWorldHyp history-joint progressive world, nonnegative
  strict-past input and one AE bound before ALL histories/horizons; continuous physical IV/V
  reads, output mask/thresholds and positive pauses. These are AmplitudeData. No
  solution, gradient identity, solver measurability, endogenous adaptation, stopping or
  regulator is a premise. The auxiliary gradient slot has no hypotheses and is ignored: the
  constructor uses fderivWithin evaluated on coordinate vectors. Independence is unnecessary
  for construction; AE is probability one for a probability measure. Scope: any case of noise
  meeting the interface, ordinary activity floor and empty initial native records. State-dependent
  amplitudes, extra boundary ranges and the mean-activity estimate remain OPEN. -/
  equations : ∀ᵐ z ∂μ, ∀ t, 0 ≤ t →
    (∀ i, e z t i = drive (input z t i) (pulse z t i) (v z t i)) ∧
    (∀ i, residue z t i = residueRead (r z t i)) ∧
    (gain z t = gainRead (fun a d ↦ reward z t d + ∑ j,
      (dp z t j - p z t j / τ a) * v z t j d a)) ∧
    (∀ i, J z t i = ψ (rawInput (e z t) (residue z t) (W z t) (x z t) i)) ∧
    (∀ i, p z t i = c (r z t i)) ∧
    (∀ i, HasDerivWithinAt (fun s ↦ p z s i) (dp z t i) (Set.Ici 0) t) ∧
    (∀ i, x z t i = x z 0 i +
      (∫ s in (0 : ℝ)..t, ν * (normalizedTarget σ g (J z s) i - x z s i)) +
      ξx z t i + K z t i) ∧
    (∀ i j, W z t i j = W z 0 i j +
      (∫ s in (0 : ℝ)..t, gain z s * ((1 - β) * p z s j *
        (e z s i - ∑ l, W z s i l * x z s l) +
        β * x z s i * (p z s j - W z s i j))) + ξW z t i j) ∧
    (∀ i b a, v z t i b a = v z 0 i b a +
      (∫ s in (0 : ℝ)..t, p z s i * η b * k
        (fun d ↦ reward z s d + ∑ j,
          (dp z s j - p z s j / τ a) * v z s j d a) b) + ξv z t i b a) ∧
    (∀ i l, HasDerivWithinAt (fun s ↦ r z s i l)
      (traceRate l * (x z t i - r z t i l)) (Set.Ici 0) t)
  /-- 02.12. DISCHARGED in the constructed CompleteRun by physicalGlobal_coordinate_fields and
  physicalBrownian_evaluatedCompleteRun. all four coordinate families are continuous on Ici 0.
  Compact path spaces use supremum-norm Borel; global paths use compact-open Borel. Prior
  physicalBrownian_adapted_stopping also gives adaptation, progressivity and global path
  measurability for S=D.toPhysicalNoiseData. Finite N,n,T,Lambda,J; ActivityParameters with
  nu,sigma>0 and 0<g<1; PresenceIndependentRegularity for the physical primitive reads, beta
  in [0,1], drive/reward/response linear growth and bounded gain; nonnegative trace rates;
  presence differentiable on the nonnegative orthant with its actual within-domain derivative
  Lipschitz on bounded subsets; F0-measurable physical start (nonnegative activity/traces,
  signed W/v); a fixed matrix with zero trace rows; finite supplied IsBrownianReal sources
  strongly adapted to F; every mu-null set in F0; a CausalWorldHyp history-joint progressive
  world, nonnegative strict-past input and one AE bound before ALL histories/horizons;
  continuous physical IV/V reads, output mask/thresholds and positive pauses. These are
  AmplitudeData. No solution, gradient identity, solver measurability, endogenous
  adaptation, stopping or regulator is a premise. The auxiliary gradient slot has no
  hypotheses and is ignored: the constructor uses fderivWithin evaluated on coordinate
  vectors. Independence is unnecessary for construction; AE is probability one for a
  probability measure. Scope: any case of noise meeting the interface, ordinary activity floor and
  empty
  initial native records. State-dependent amplitudes, extra boundary ranges and the mean-
  activity estimate remain OPEN. -/
  continuous : ∀ᵐ z ∂μ,
    (∀ i, ContinuousOn (fun t ↦ x z t i) (Set.Ici 0)) ∧
    (∀ i j, ContinuousOn (fun t ↦ W z t i j) (Set.Ici 0)) ∧
    (∀ i b a, ContinuousOn (fun t ↦ v z t i b a) (Set.Ici 0)) ∧
    (∀ i l, ContinuousOn (fun t ↦ r z t i l) (Set.Ici 0))
  /-- 02.12. DISCHARGED in the constructed CompleteRun by physicalGlobal_coordinate_fields and
  physicalBrownian_evaluatedCompleteRun. activity and zero-noise traces stay nonnegative at
  every t>=0; W/v remain signed and no trace push is added. Finite N,n,T,Lambda,J;
  ActivityParameters with nu,sigma>0 and 0<g<1; PresenceIndependentRegularity for the physical
  primitive reads, beta in [0,1], drive/reward/response linear growth and bounded gain;
  nonnegative trace rates; presence differentiable on the nonnegative orthant with its actual
  within-domain derivative Lipschitz on bounded subsets; F0-measurable physical start
  (nonnegative activity/traces, signed W/v); a fixed matrix with zero trace rows; finite
  supplied IsBrownianReal sources strongly adapted to F; every mu-null set in F0; a
  CausalWorldHyp history-joint progressive world, nonnegative strict-past input and one AE
  bound before ALL histories/horizons; continuous physical IV/V reads, output mask/thresholds
  and positive pauses. These are AmplitudeData. No solution, gradient identity, solver
  measurability, endogenous adaptation, stopping or regulator is a premise. The auxiliary
  gradient slot has no hypotheses and is ignored: the constructor uses fderivWithin evaluated
  on coordinate vectors. Independence is unnecessary for construction; AE is probability one
  for a probability measure. Scope: any case of noise meeting the interface, ordinary activity
  floor and
  empty initial native records. State-dependent amplitudes, extra boundary ranges and the
  mean-activity estimate remain OPEN. -/
  nonnegative : ∀ᵐ z ∂μ, ∀ t, 0 ≤ t →
    (∀ i, 0 ≤ x z t i) ∧ (∀ i l, 0 ≤ r z t i l)
  /-- 02.12. DISCHARGED in the constructed CompleteRun by constantLoading_zero and
  physicalBrownian_evaluatedCompleteRun. Each original loaded activity/relation/value
  innovation is zero initially on one AE event; a finite supplied IsBrownianReal family and
  fixed matrix suffice for this field, with no independence or completion requirement. The
  complete constructor uses the following additional primitive hypotheses. Finite
  N,n,T,Lambda,J; ActivityParameters with nu,sigma>0 and 0<g<1; PresenceIndependentRegularity
  for the physical primitive reads, beta in [0,1], drive/reward/response linear growth and
  bounded gain; nonnegative trace rates; presence differentiable on the nonnegative orthant
  with its actual within-domain derivative Lipschitz on bounded subsets; F0-measurable
  physical start (nonnegative activity/traces, signed W/v); a fixed matrix with zero trace
  rows; finite supplied IsBrownianReal sources strongly adapted to F; every mu-null set in F0;
  a CausalWorldHyp history-joint progressive world, nonnegative strict-past input and one AE
  bound before ALL histories/horizons; continuous physical IV/V reads, output mask/thresholds
  and positive pauses. These are AmplitudeData. No solution, gradient identity, solver
  measurability, endogenous adaptation, stopping or regulator is a premise. The auxiliary
  gradient slot has no hypotheses and is ignored: the constructor uses fderivWithin evaluated
  on coordinate vectors. Independence is unnecessary for construction; AE is probability one
  for a probability measure. Scope: any case of noise meeting the interface, ordinary activity
  floor and
  empty initial native records. State-dependent amplitudes, extra boundary ranges and the
  mean-activity estimate remain OPEN. -/
  innovation_zero : ∀ᵐ z ∂μ,
    (∀ i, ξx z 0 i = 0) ∧ (∀ i j, ξW z 0 i j = 0) ∧
    (∀ i b a, ξv z 0 i b a = 0)
  /-- 02.12. DISCHARGED in the constructed CompleteRun by physicalGlobal_reflection_field and
  physicalBrownian_evaluatedCompleteRun. K=G_z.realPush starts at zero, is continuous and
  monotone on Ici 0, and is flat on every closed interval of strictly positive actual
  activity. Global push restriction identifies the actual finite minimal regulators;
  arbitrary-push uniqueness and horizon/endpoint agreement are retained. Finite
  N,n,T,Lambda,J; ActivityParameters with nu,sigma>0 and 0<g<1; PresenceIndependentRegularity
  for the physical primitive reads, beta in [0,1], drive/reward/response linear growth and
  bounded gain; nonnegative trace rates; presence differentiable on the nonnegative orthant
  with its actual within-domain derivative Lipschitz on bounded subsets; F0-measurable
  physical start (nonnegative activity/traces, signed W/v); a fixed matrix with zero trace
  rows; finite supplied IsBrownianReal sources strongly adapted to F; every mu-null set in F0;
  a CausalWorldHyp history-joint progressive world, nonnegative strict-past input and one AE
  bound before ALL histories/horizons; continuous physical IV/V reads, output mask/thresholds
  and positive pauses. These are AmplitudeData. No solution, gradient identity, solver
  measurability, endogenous adaptation, stopping or regulator is a premise. The auxiliary
  gradient slot has no hypotheses and is ignored: the constructor uses fderivWithin evaluated
  on coordinate vectors. Independence is unnecessary for construction; AE is probability one
  for a probability measure. Scope: any case of noise meeting the interface, ordinary activity
  floor and
  empty initial native records. State-dependent amplitudes, extra boundary ranges and the
  mean-activity estimate remain OPEN. -/
  reflection : ∀ᵐ z ∂μ, ∀ i,
    K z 0 i = 0 ∧ ContinuousOn (fun t ↦ K z t i) (Set.Ici 0) ∧
    MonotoneOn (fun t ↦ K z t i) (Set.Ici 0) ∧
    ∀ a b, 0 ≤ a → a ≤ b → (∀ t ∈ Set.Icc a b, 0 < x z t i) →
      K z a i = K z b i

  /-- 02.12. DISCHARGED in the constructed CompleteRun by evaluatedGlobal_native_focus and
  physicalBrownian_evaluatedCompleteRun. physicalReadReal_eq identifies the extended Y with
  the actual physical read. Actual minimum guards are continuous and the own global half-open
  pulse equals nativeScheduleOfPaths on every finite horizon. Native pulse congruence handles
  the proof-bearing schedule constructor without assuming equal records. Own finite focus-
  history identification, stopping and count caps are separately proved. Finite
  N,n,T,Lambda,J; ActivityParameters with nu,sigma>0 and 0<g<1; PresenceIndependentRegularity
  for the physical primitive reads, beta in [0,1], drive/reward/response linear growth and
  bounded gain; nonnegative trace rates; presence differentiable on the nonnegative orthant
  with its actual within-domain derivative Lipschitz on bounded subsets; F0-measurable
  physical start (nonnegative activity/traces, signed W/v); a fixed matrix with zero trace
  rows; finite supplied IsBrownianReal sources strongly adapted to F; every mu-null set in F0;
  a CausalWorldHyp history-joint progressive world, nonnegative strict-past input and one AE
  bound before ALL histories/horizons; continuous physical IV/V reads, output mask/thresholds
  and positive pauses. These are AmplitudeData. No solution, gradient identity, solver
  measurability, endogenous adaptation, stopping or regulator is a premise. The auxiliary
  gradient slot has no hypotheses and is ignored: the constructor uses fderivWithin evaluated
  on coordinate vectors. Independence is unnecessary for construction; AE is probability one
  for a probability measure. Scope: any case of noise meeting the interface, ordinary activity
  floor and
  empty initial native records. State-dependent amplitudes, extra boundary ranges and the
  mean-activity estimate remain OPEN. -/
  native_focus : ∃ hp : 0 < ρ, ∀ᵐ z ∂μ,
    ∃ hc : ∀ i, ContinuousOn
      (fun t ↦ min (x z t i - α) (Y (x z t i) (v z t i) - ι)) (Set.Ici 0),
      ∀ H, 0 ≤ H → ∀ t ∈ Set.Icc 0 H, ∀ i, pulse z t i =
        nativeFocusPulse (nativeScheduleOfPaths
          (fun t i ↦ min (x z t i - α) (Y (x z t i) (v z t i) - ι))
          (fun t i ↦ Y (x z t i) (v z t i)) H ρ hp hc) t i
  /-- 02.12. DISCHARGED in the constructed CompleteRun by evaluatedGlobal_native_action and
  physicalBrownian_evaluatedCompleteRun. The exact field is positive action pause and
  continuity of the masked actual O guard on Ici 0; physicalReadReal_eq identifies O. Actual
  chronological records, strict-past world identification, all-horizon caps, stopping and
  causality are additional proved outputs. Finite N,n,T,Lambda,J; ActivityParameters with
  nu,sigma>0 and 0<g<1; PresenceIndependentRegularity for the physical primitive reads, beta
  in [0,1], drive/reward/response linear growth and bounded gain; nonnegative trace rates;
  presence differentiable on the nonnegative orthant with its actual within-domain derivative
  Lipschitz on bounded subsets; F0-measurable physical start (nonnegative activity/traces,
  signed W/v); a fixed matrix with zero trace rows; finite supplied IsBrownianReal sources
  strongly adapted to F; every mu-null set in F0; a CausalWorldHyp history-joint progressive
  world, nonnegative strict-past input and one AE bound before ALL histories/horizons;
  continuous physical IV/V reads, output mask/thresholds and positive pauses. These are
  AmplitudeData. No solution, gradient identity, solver measurability, endogenous
  adaptation, stopping or regulator is a premise. The auxiliary gradient slot has no
  hypotheses and is ignored: the constructor uses fderivWithin evaluated on coordinate
  vectors. Independence is unnecessary for construction; AE is probability one for a
  probability measure. Scope: any case of noise meeting the interface, ordinary activity floor and
  empty
  initial native records. State-dependent amplitudes, extra boundary ranges and the mean-
  activity estimate remain OPEN. -/
  native_action : 0 < θ ∧ ∀ᵐ z ∂μ, ∀ i, ContinuousOn
    (fun t ↦ if outputs i then O (x z t i) (v z t i) - ω else -1) (Set.Ici 0)

/-- 02.20 RP10: a uniform corridor for any finite family of continuous reads.
The read can be activity, value, O, or the joint IV guard with its verified error.
No clock or label preservation is a field. constantAmplitude_frozenTubes now
constructs state/activity and both native score certificates from the primitive
AmplitudeData, a probability measure, physical C1 score regularity,
a verified deterministic FrozenReference and FrozenCorridorControl. The control
requires nonnegative input/reference radii and clearance, measurable world event
with mass >=1-epsilon_u, reference/input/start bounds, positive Brownian source
levels with absolute matrix row sums <=dw, ordinary prefix input/focus integral
budgets, and the strict computed error<clearance test. The complete drift's K,M
are derived from coefficients; actual equations and enclosure are not premises.
This proves 02.20 paragraph 4 for the ordinary activity floor, with error
E=2(d0+dw+K(Delta_u+Delta_q)+MH)exp(2KH), and score errors 2KY*E,2KO*E.
Sharp RP7 activity/trace ceilings and RP9's weighted activity-only convolution
remain open. Arbitrary supplied-read uses still require their own certificate. -/
structure Tube {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (actual : Ω → I → ℝ → ℝ) (reference : I → ℝ → ℝ) (H error ε : ℝ) where
  /-- 02.20 RP10: the common corridor event. Under the primitive/reference/
  quantitative hypotheses above, physical_frozen_tubes constructs it from the
  measurable source-failure envelope, world event and common AE construction
  event. State, attention and output use exactly the SAME set. -/
  good : Set Ω
  /-- 02.20 RP10: DISCHARGED for the constructed frozen
  Tubes by physical_frozen_event, frozen_good_spec and physical_frozen_tubes.
  Under the primitive/reference/control hypotheses above, noise_excursion_event
  combines the driver's stray bound, the explicitly measurable world
  event and the F0-measurable construction event; no corridor measurability is
  supplied. General Tube callers retain this field's stated requirement. -/
  measurable_good : MeasurableSet good
  /-- 02.20.
  The supplied measure's real-valued mass is at least 1-epsilon. DISCHARGED
  by physical_frozen_event and physical_frozen_tubes for the primitive data,
  probability measure, verified reference and control above, with epsilon=
  min(1,epsilon_u+sum_j 2exp(-a_j^2/(2H))) for H>0; source failure is zero
  for H=0. Positive SOURCE levels a_j price arbitrary correlated matrix rows
  via sum_j abs(matrix_ij)*a_j<=dw. The world mass premise is explicit; the
  innovation mass and common-event mass are derived, with no independence. -/
  mass : 1 - ε ≤ μ.real good
  /-- 02.20 RP9: a uniform norm allowance is nonnegative. For the constructed
  frozen Tubes, frozenCorridorError_nonneg proves this from the nonnegative
  control radii/budgets/horizon and coefficient-derived constants; nonnegative
  physical score constants give the two score allowances. -/
  error_nonneg : 0 ≤ error
  /-- 02.20.
  On every realization in the certified event, every compared actual read differs from its
  reference by at most error at each time in [0,H]. DISCHARGED for the above
  primitive/reference/control hypotheses by coupled_frozen_corridor,
  physical_frozen_event and physical_frozen_tubes: integrable forcing,
  full-coefficient K/M bounds, reflection/Gronwall and strict first-contact
  exclusion derive E; physicalScore_fullState_bound derives both score distances.
  Neither actual path enclosure nor a target/score corridor is a premise.
  frozen_state_margin, frozen_score_margin and frozen_joint_margin instantiate
  RP12 and derive threshold-event measurability for these actual Tubes. -/
  distance : ∀ z ∈ good, ∀ i t, t ∈ Set.Icc 0 H →
    |actual z i t - reference i t| ≤ error

/-- SE1 comparison and 03.12: scalar comparisons up to the actual first hit,
with an explicit enclosure-failure allowance. ORDER 1882 constructs every field
in constantScalarPassage: primitive PhysicalNoiseData on a probability space,
H>0, verified FrozenReference/FrozenCorridorControl, a stopped target enclosure
with nonnegative endpoints, deterministic nonnegative start, and sigma>0 times
a supplied Brownian path identified AE with the SAME actual innovation.
singleSourceScalarPassage derives that identification from a single-source
matrix row. General correlated row normalization and random-start probability
integration remain separate gaps. The comparison itself allows random starts
and arbitrary continuous constant-matrix innovations. No post-hit ordering,
passage estimate or enclosure independence is assumed. -/
structure ScalarPassage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lower actual upper : Ω → ℝ → ℝ) (H need lowerBound upperBound ε : ℝ) where
  /-- SE1 SE9--SE13: CONSTRUCTED as FrozenCorridorControl.good by
  corridorScalarPassage/constantScalarPassage under the primitive probability,
  verified reference and corridor controls above. The same event certifies the
  stopped target enclosure; the universal [0,1-g] enclosure is proved by
  corridor_scalar_universal_enclosure, with tighter target bounds explicit. -/
  good : Set Ω
  /-- SE1 SE10: DISCHARGED by frozen_good_spec in corridorScalarPassage.
  Hypotheses are primitive probability data, verified reference
  and FrozenCorridorControl, including its measurable world event. Source
  failure envelopes and the common construction event supply measurability. -/
  measurable_good : MeasurableSet good
  /-- SE1: DISCHARGED in corridorScalarPassage by frozen_good_spec and
  probReal_add_probReal_compl. Under the same primitive probability/reference/
  corridor hypotheses, outside mass is at most P.failure, the clipped world
  allowance plus the noise driver's stray failure. No independence between
  that event and either comparison process is needed. -/
  failure : μ.real goodᶜ ≤ ε
  /-- 02.12: DISCHARGED by scalarNativeSearch/native_search_exists in
  corridorScalarPassage. For primitive run data and H>=0,
  actualScalarPath is continuous. Its guard is that path minus need, its score
  is that same path and release is zero. No hit or winning time is supplied. -/
  actual_search : ∀ z ∈ good, NativeSearch
    (fun t (_ : Fin 1) ↦ actual z t - need) (fun t (_ : Fin 1) ↦ actual z t) 0 H
  /-- SE1 comparison: DISCHARGED by corridor_scalar_comparison, through
  actualScalar_comparison, physical_scalar_comparison and
  scalar_same_innovation_order. Hypotheses: primitive data,
  verified reference/corridor and ScalarTargetEnclosure on its good event until
  first actual hit. Actual equations and minimal regulators are derived; both
  OU paths use the actual start/innovation. No path order is a premise and no
  extension of the order beyond first hit is claimed. -/
  comparison : ∀ z ∈ good, ∀ t, t ∈ Set.Icc 0 H →
    (∀ s, 0 ≤ s → s < t → actual z s < need) →
    lower z t ≤ actual z t ∧ actual z t ≤ upper z t
  /-- 02.12: DISCHARGED by actualScalarPath_measurable and
  scalarHit_measurable/scalarHit_iff_extension. Primitive
  data and H>=0 suffice; compact-time projection gives the measurable closed
  threshold event, including endpoint contact. actual_scalar_native_times_measurable
  additionally proves measurability of the native hit time with H+1 deferral. -/
  measurable_actual : MeasurableSet {z | ∃ t ∈ Set.Icc 0 H, need ≤ actual z t}
  /-- SE1, 02.12: DISCHARGED by actualScalarOU_measurable and
  scalarHit_measurable/scalarHit_iff_extension. Primitive
  data, H>=0 and fixed targets suffice, including random F0 starts. Picard
  measurability derives the comparison-path maps; compact projection gives
  their hit events and actual_scalar_native_times_measurable gives their times. -/
  measurable_comparisons :
    MeasurableSet {z | ∃ t ∈ Set.Icc 0 H, need ≤ lower z t} ∧
    MeasurableSet {z | ∃ t ∈ Set.Icc 0 H, need ≤ upper z t}
  /-- SE1: DISCHARGED by scalarOU_passage_lower in constantScalarPassage.
  Additional hypotheses: probability measure, H>0, sigma>0, nonnegative lower
  target and deterministic nonnegative start, and same actual innovation AE
  equal to sigma B for a supplied Brownian B. Its continuous family is already
  proved measurable. If m(H)>need the bound is max(0,1-2 exp(-(m(H)-need)^2/
  (8 sigma^2 H))); otherwise zero. m is the deterministic exponential reference.
  The single-source matrix constructor proves the primitive noise identity.
  Arbitrary-row normalization/random-start integration remain exact gaps. -/
  lower_passage : lowerBound ≤ μ.real {z | ∃ t ∈ Set.Icc 0 H, need ≤ lower z t}
  /-- SE1: DISCHARGED by scalarOU_passage_upper in constantScalarPassage.
  Additional hypotheses: probability measure, H>0, sigma>0, nonnegative upper
  target and deterministic nonnegative start, and same actual innovation AE
  equal to sigma B. Let D=max(start,m(H)). If D<need the bound is
  min(1,2 exp(-(need-D)^2/(8 sigma^2 H))); otherwise one. This is the proved
  dissipative Brownian-maximal bound, not SE7's sharper weighted-OU variance
  formula or B7's exact distribution. General row/random-start and zero-noise/
  zero-horizon explicit-probability constructor branches remain separate. -/
  upper_passage : μ.real {z | ∃ t ∈ Set.Icc 0 H, need ≤ upper z t} ≤ upperBound

/-- 02.20.
For a supplied probability distribution and Tube, at a time in [0,H] where the reference read
exceeds level plus error, a measurable event that the actual read exceeds level has
probability at least 1 − ε. This is 02.20's single-read margin consequence of the supplied
corridor. -/
theorem tube_margin {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {actual : Ω → I → ℝ → ℝ} {reference : I → ℝ → ℝ}
    {H error ε level t : ℝ} (tube : Tube μ actual reference H error ε)
    (i : I) (ht : t ∈ Set.Icc 0 H) (hm : level + error < reference i t)
    (_measurable_event : MeasurableSet {z | level < actual z i t}) :
    1 - ε ≤ μ.real {z | level < actual z i t} := by
  apply tube.mass.trans (measureReal_mono ?_)
  intro z hz
  have hd := (abs_le.mp (tube.distance z hz i t ht)).1
  dsimp
  linarith

/-- 03.7, 02.12.
For a supplied native search whose release is no later than H, a candidate qualifying at H
forces some recorded event between release and H. This is the finite-search consequence of
02.12 used in 03.7. -/
theorem native_deadline {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}
    (search : NativeSearch guard score release H) (hH : release ≤ H)
    (i : Fin N) (hi : 0 ≤ guard H i) :
    ∃ t j, search.event = some (t, j) ∧ release ≤ t ∧ t ≤ H := by
  cases he : search.event with
  | none => exact False.elim ((not_lt.mpr hi) (search.deferred he H ⟨hH, le_rfl⟩ i))
  | some ev =>
    exact ⟨ev.1, ev.2, rfl, (search.attained ev.1 ev.2 he).1,
      (search.attained ev.1 ev.2 he).2.1⟩

/-- 03.7, SE1.
Under a supplied probability distribution, measurable hit events, a certified event with
failure at most ε, ordering of the comparison paths through the actual first hit, an ordinary
actual first-hit search on that event, and comparison-hit probability bounds lo and hi, the
actual probability of hitting need during [0,H] lies between lo − ε and hi + ε. This is SE1's
unclipped event-inclusion sandwich; independence and exact scalar passage functions are
unnecessary. -/
theorem scalar_passage_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {lower actual upper : Ω → ℝ → ℝ}
    {H need lo hi ε : ℝ} (bounds : ScalarPassage μ lower actual upper H need lo hi ε) :
    lo - ε ≤ μ.real {z | ∃ t ∈ Set.Icc 0 H, need ≤ actual z t} ∧
    μ.real {z | ∃ t ∈ Set.Icc 0 H, need ≤ actual z t} ≤ hi + ε := by
  have hl : {z | ∃ t ∈ Set.Icc 0 H, need ≤ lower z t} ⊆
      {z | ∃ t ∈ Set.Icc 0 H, need ≤ actual z t} ∪ bounds.goodᶜ := by
    rintro z ⟨t, ht, hh⟩
    by_cases hz : z ∈ bounds.good
    · left
      let search := bounds.actual_search z hz
      cases he : search.event with
      | none =>
        have hbefore : ∀ s, 0 ≤ s → s < t → actual z s < need := by
          intro s hs hst
          have hneg := search.deferred he s ⟨hs, hst.le.trans ht.2⟩ 0
          change actual z s - need < 0 at hneg
          linarith
        exact ⟨t, ht, hh.trans (bounds.comparison z hz t ht hbefore).1⟩
      | some ev =>
        have hat := search.attained ev.1 ev.2 he
        exact ⟨ev.1, ⟨hat.1, hat.2.1⟩, by
          have hqual := hat.2.2
          change 0 ≤ actual z ev.1 - need at hqual
          linarith⟩
    · exact Or.inr hz
  have hu : {z | ∃ t ∈ Set.Icc 0 H, need ≤ actual z t} ⊆
      {z | ∃ t ∈ Set.Icc 0 H, need ≤ upper z t} ∪ bounds.goodᶜ := by
    rintro z ⟨t, ht, hh⟩
    by_cases hz : z ∈ bounds.good
    · left
      let search := bounds.actual_search z hz
      cases he : search.event with
      | none =>
        have hneg := search.deferred he t ht 0
        change actual z t - need < 0 at hneg
        linarith
      | some ev =>
        have hat := search.attained ev.1 ev.2 he
        have hbefore : ∀ s, 0 ≤ s → s < ev.1 → actual z s < need := by
          intro s hs hst
          have hneg := search.earliest ev.1 ev.2 he s hs hst 0
          change actual z s - need < 0 at hneg
          linarith
        have hcompare := (bounds.comparison z hz ev.1 ⟨hat.1, hat.2.1⟩ hbefore).2
        refine ⟨ev.1, ⟨hat.1, hat.2.1⟩, ?_⟩
        have hqual := hat.2.2
        change 0 ≤ actual z ev.1 - need at hqual
        linarith
    · exact Or.inr hz
  have hlm := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le _ _)
  have hum := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
  constructor <;> linarith [bounds.lower_passage, bounds.upper_passage, bounds.failure]

end
end MindFormal
