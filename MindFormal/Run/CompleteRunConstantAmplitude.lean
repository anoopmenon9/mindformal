import MindFormal.Equations.CanonicalPresence
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- 02.12, EQUATIONS §2: all primitive hypotheses for the run, for any case of noise.
Finite physical coordinates; a measure/filtration with all null sets in F0; F0-measurable
physical start; the case's noise, read only through its driver, which meets the interface,
with zero trace rows; physical C1 reads/growth/bounded gain,
nonnegative trace rates, differentiable presence with actual derivative Lipschitz
on bounded parts of the nonnegative orthant; a nonnegative history-progressive
causal world with ONE AE bound before all histories/horizons; continuous physical
IV/V scores, arbitrary output mask/thresholds and positive pauses. The auxiliary
data.presenceDerivative slot is ignored and has NO hypotheses. Its canonical
replacement is calculated from data.presence. No run, equation, measurable
solver, native clock, adaptation, regulator or stopping time is supplied. -/
structure AmplitudeData (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  μ : Measure Ω
  filtration : Filtration ℝ≥0 mΩ
  complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[filtration 0] s
  data : MindDriftData (Fin N) n T Λ
  regular : PresenceIndependentRegularity data
  presence_differentiable : DifferentiableOn ℝ data.presence {r | 0 ≤ r}
  presence_derivative_lipschitz :
    LipschitzOnBalls (fderivWithin ℝ data.presence {r | 0 ≤ r}) {r | 0 ≤ r}
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : Ω → PhysicalState N n T Λ
  start_measurable : Measurable[filtration 0] (fun z ↦ (start z).val)
  noise : 𝒩.Data μ filtration
  trace_zero : ∀ t z i l, (𝒩.driver noise).path t z (.inr (.inr (.inr (i, l)))) = 0
  world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ
  causal : CausalWorldHyp μ filtration world
  nonnegative : ∀ z h, ChronologicalHistory h → ∀ t, 0 ≤ t →
    0 ≤ strictPastInput world t h z
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  reads : PhysicalNativeReads N n T

/-- 02.12: the primitive hypotheses for constant noise, the one built case: a fixed matrix
loading, with zero trace rows, of a finite supplied strongly adapted Brownian family. -/
abbrev ConstantAmplitudeData (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :=
  AmplitudeData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: construct all solver/stochastic data with the canonical presence
gradient. Derivative regularity is proved from the actual derivative; it is
neither a supplied vector field nor an identification assumption. -/
def AmplitudeData.toPhysicalNoiseData (D : AmplitudeData Ω N n T Λ J 𝒩) :
    PhysicalNoiseData Ω N n T Λ J 𝒩 where
  μ := D.μ
  filtration := D.filtration
  complete := D.complete
  data := canonicalPresenceData D.data
  regular := canonicalPresence_regular_of_primitives D.data D.regular
    D.presence_derivative_lipschitz
  rate_nonneg := D.rate_nonneg
  start := D.start
  start_measurable := D.start_measurable
  noise := D.noise
  trace_zero := D.trace_zero
  world := D.world
  causal := D.causal
  nonnegative := D.nonnegative
  pause := D.pause
  pause_pos := D.pause_pos
  reads := D.reads

/-- 02.12: the solver data for constant noise. -/
abbrev AmplitudeData.toPhysicalBrownianData (D : ConstantAmplitudeData Ω N n T Λ J) :
    PhysicalNoiseData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  D.toPhysicalNoiseData

/-- 02.12, EQUATIONS §2: the actual CompleteRun value for the constructed
run, for any case of noise, with every field proved and every evaluated array named
in PhysicalNoiseData.EvaluatedCompleteRun. The full primitive hypothesis list
is AmplitudeData: finite coordinates, completed F0, the case's noise driver meeting the
interface with zero trace rows, measurable physical start,
physical C1/growth/bounded-gain coefficients,
nonnegative rates, presence differentiable with actual derivative Lipschitz on
bounded orthant subsets, nonnegative history-progressive causal world with one
AE all-history/all-horizon bound, continuous physical IV/V reads and positive
pauses. W/v may be signed, coordinates may share innovations, and independence
is unnecessary. The presence gradient identity is DERIVED from the derivative
definition and §2 differentiability; it is not an extra premise. Ordinary activity
floor and empty initial native records are the boundary/record scope. AE means
probability one when the supplied measure is a probability measure. The claims
of 02.12 beyond this theorem remain OPEN: a built case of state-dependent amplitudes, extra
product-boundary ranges, and the mean-activity estimate. For constant noise, stochastic
existence is conditional on a supplied Brownian family, not a construction of Wiener
measure. -/
theorem completeRun_constantAmplitude (D : AmplitudeData Ω N n T Λ J 𝒩) :
    D.toPhysicalNoiseData.EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  exact canonicalPresence_hasFDeriv D.data D.presence_differentiable

end
end MindFormal
