import MindFormal.Tools.EncounterIncidence.Expectation
import MindFormal.Chapters.Ch13.EncounterIncidence.Ratios
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Curves
set_option linter.style.header false

namespace MindFormal.EncounterIncidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Prospect
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- DW6.4's statistical assertions, including zero conditional presences.
The probability is the measure of the event, not a quoted number. -/
structure IncidenceLaw (μ : Measure Ω) (C : Ω → ℝ) (A : Set Ω) : Prop where
  event_nonneg : 0 ≤ conditionalPresence μ C A
  nonevent_nonneg : 0 ≤ conditionalPresence μ C Aᶜ
  event_joint : (∫ ω in A, C ω ∂μ) = μ.real A * conditionalPresence μ C A
  nonevent_joint : (∫ ω in Aᶜ, C ω ∂μ) =
    (1 - μ.real A) * conditionalPresence μ C Aᶜ
  total : (∫ ω, C ω ∂μ) = μ.real A * conditionalPresence μ C A +
    (1 - μ.real A) * conditionalPresence μ C Aᶜ
  total_pos : 0 < ∫ ω, C ω ∂μ
  ratio : incidence μ C A =
    exposureWeight (μ.real A) (conditionalPresence μ C A) (conditionalPresence μ C Aᶜ)
  difference : incidence μ C A - μ.real A =
    μ.real A * (1 - μ.real A) * (conditionalPresence μ C A - conditionalPresence μ C Aᶜ) /
      (μ.real A * conditionalPresence μ C A + (1 - μ.real A) * conditionalPresence μ C Aᶜ)
  lower : 0 ≤ incidence μ C A
  upper : incidence μ C A ≤ 1
  above : μ.real A < incidence μ C A ↔ conditionalPresence μ C Aᶜ < conditionalPresence μ C A
  below : incidence μ C A < μ.real A ↔ conditionalPresence μ C A < conditionalPresence μ C Aᶜ
  matched : incidence μ C A = μ.real A ↔ conditionalPresence μ C A = conditionalPresence μ C Aᶜ
  zero : incidence μ C A = 0 ↔ conditionalPresence μ C A = 0
  one : incidence μ C A = 1 ↔ conditionalPresence μ C Aᶜ = 0

theorem statistical_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (hC : Integrable C μ) (hC₀ : ∀ ω, 0 ≤ C ω)
    (hp : 0 < μ.real A) (hp1 : μ.real A < 1)
    (hd : 0 < μ.real A * conditionalPresence μ C A +
      (1 - μ.real A) * conditionalPresence μ C Aᶜ) : IncidenceLaw μ C A := by
  obtain ⟨he, hn, ht⟩ := conditional_partition μ hA hC hp hp1
  have hc₁ := conditionalPresence_nonneg μ A hC₀
  have hc₀ := conditionalPresence_nonneg μ Aᶜ hC₀
  have hr : incidence μ C A =
      exposureWeight (μ.real A) (conditionalPresence μ C A) (conditionalPresence μ C Aᶜ) := by
    rw [incidence, he, ht]
    rfl
  obtain ⟨hl, hu, hz, ho⟩ := ratio_bounds hp hp1 hc₁ hc₀ hd
  obtain ⟨ha, hb, hm⟩ := exposure_tests hp hp1 hd
  refine ⟨hc₁, hc₀, he, hn, ht, by rwa [ht], hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    exact exposure_difference _ _ _ hd
  all_goals rwa [hr]

variable {N n : ℕ} {T Λ J : Type*}

/-- A given physical history and its law, read with the original instance's
presence and native output. No finiteness assumption on the driver index J,
solver construction, stationarity, or restriction on its noise is imposed.
The algebra holds for every such history, hence for every compatible run. -/
structure Observation where
  mind : EquationInstance N n T Λ J
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  path : Ω → ℝ → PhysicalState N n T Λ
  presence_nonnegative : ∀ r, 0 ≤ r → 0 ≤ mind.presence r

/-- The existing own-noise experiment embeds without changing its path,
measure, instance, innovations or native reads. The general statements below
also apply to given histories with an infinite driver index. -/
def Observation.ofExperiment [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) :
    Observation (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) where
  mind := E.mind
  μ := E.ground.μ
  probability := E.ground.probability
  path ω := (E.supportHistory ω).realPath
  presence_nonnegative := E.admission.presence_nonnegative

/-- Presence on the existing experiment's own complete noisy path. -/
def nativePresence (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N) : Ω → ℝ :=
  fun ω ↦ E.mind.presence (mindTrace (E.path ω t).val i)

theorem nativePresence_nonneg (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N) :
    ∀ ω, 0 ≤ nativePresence E t i ω := by
  intro ω
  apply E.presence_nonnegative
  exact (E.path ω t).property.2 i

def nativeValue (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N)
    (b : Fin n) (a : T) : Ω → ℝ := fun ω ↦ mindValue (E.path ω t).val i b a

/-- The source's actual presence derivative, with no finite-trace gradient
or finite-driver representation imposed on the given history. -/
def nativeVelocity (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N) : Ω → ℝ :=
  fun ω ↦ deriv (fun s ↦ nativePresence E s i ω) t

def nativeRetention (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N)
    (a : T) : Ω → ℝ := fun ω ↦
  nativePresence E t i ω * (nativePresence E t i ω / E.mind.τ a -
    nativeVelocity E t i ω)

def nativeOther (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (t : ℝ) (i : Fin N)
    (b : Fin n) (a : T) : Ω → ℝ := fun ω ↦
  ∑ j ∈ Finset.univ.erase i,
    (nativeVelocity E t j ω - nativePresence E t j ω / E.mind.τ a) *
      nativeValue E t j b a ω

def nativeOutput (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  E.mind.reads.output (physicalReadState i (E.path ω t))

/-- Calibration acts on the actual IV/V output. Its hypotheses use the
unadjusted mean value, the complete residual and learning scale separately;
none supplies the incidence or the desired comparison. -/
theorem native_calibrated_mean (E : Observation (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J))
    (t : ℝ) (i : Fin N) (b : Fin n) (a : T) (A : Set Ω) {d₀ d₁ : ℝ}
    (M : StationaryMoments E.μ (nativePresence E t i) (nativeValue E t i b a)
      (nativeRetention E t i a) (nativeOther E t i b a) A d₀ d₁)
    (hC : 0 < ∫ ω, nativePresence E t i ω ∂E.μ) (hd₁ : 0 < d₁)
    (ω : Ω) (readTime : ℝ) (output : Fin N) (offset gain baseline unit : ℝ)
    (hunit : 0 < unit)
    (hroute : nativeOutput E ω readTime output =
      offset + gain * (∫ z, nativeValue E t i b a z ∂E.μ))
    (hresidual : baseline = offset + gain * learnedResidual E.μ
      (nativePresence E t i) (nativeValue E t i b a)
      (nativeRetention E t i a) (nativeOther E t i b a) d₀)
    (hscale : unit = gain * (d₁ * learningScale E.μ
      (nativePresence E t i) (nativeRetention E t i a))) :
    (nativeOutput E ω readTime output - baseline) / unit =
      incidence E.μ (nativePresence E t i) A := by
  have hm := calibrated_mean E.μ M hC hd₁
  have hs : d₁ * learningScale E.μ
      (nativePresence E t i) (nativeRetention E t i a) ≠ 0 :=
    (mul_pos hd₁ (div_pos hC M.mean_retention_pos)).ne'
  apply (div_eq_iff hunit.ne').mpr
  rw [hroute, hresidual, hscale]
  have he := (div_eq_iff hs).mp hm
  linear_combination gain * he

/-- The statistical experiment is given, on its own noise. Duration
accounting identifies its event time probability with the displayed p.
It neither asserts stationarity nor acquires a new experiment. -/
structure Episodes (p : ℝ) where
  experiment : Observation (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J)
  time : ℝ
  code : Fin N
  event : Set Ω
  measurable : MeasurableSet event
  integrable : Integrable (nativePresence experiment time code) experiment.μ
  duration : experiment.μ.real event = p

def Episodes.eventPresence {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) : ℝ :=
  conditionalPresence X.experiment.μ
    (nativePresence X.experiment X.time X.code) X.event

def Episodes.noneventPresence {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) : ℝ :=
  conditionalPresence X.experiment.μ
    (nativePresence X.experiment X.time X.code) X.eventᶜ

def Episodes.coefficient {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) : ℝ :=
  incidence X.experiment.μ (nativePresence X.experiment X.time X.code) X.event

theorem Episodes.law {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence) :
    IncidenceLaw X.experiment.μ (nativePresence X.experiment X.time X.code) X.event := by
  have : IsProbabilityMeasure X.experiment.μ := X.experiment.probability
  apply statistical_law X.experiment.μ X.measurable X.integrable
    (nativePresence_nonneg X.experiment X.time X.code)
  · rwa [X.duration]
  · rwa [X.duration]
  · simpa only [X.duration, Episodes.eventPresence, Episodes.noneventPresence] using hd

theorem Episodes.coefficient_eq {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence) :
    X.coefficient = exposureWeight p X.eventPresence X.noneventPresence := by
  simpa only [Episodes.coefficient, X.duration, Episodes.eventPresence,
    Episodes.noneventPresence] using (X.law hp hp1 hd).ratio

/-- This is the source's additional decision interpretation, kept separate
from incidence. The full joint-moment balance, positive mean retention,
covariance, other content and actual native output calibration are explicit.
No field is an equality to the desired incidence coefficient. -/
structure CalibratedEpisodes {p : ℝ} (X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p) where
  component : Fin n
  horizon : T
  identity_response : ∀ δ, X.experiment.mind.response δ component = δ component
  baselineDelivery : ℝ
  baselineDelivery_nonneg : 0 ≤ baselineDelivery
  eventDelivery : ℝ
  eventDelivery_pos : 0 < eventDelivery
  moments : StationaryMoments X.experiment.μ
    (nativePresence X.experiment X.time X.code)
    (nativeValue X.experiment X.time X.code component horizon)
    (nativeRetention X.experiment X.time X.code horizon)
    (nativeOther X.experiment X.time X.code component horizon)
    X.event baselineDelivery eventDelivery
  sample : Ω
  readTime : ℝ
  output : Fin N
  offset : ℝ
  gain : ℝ
  baseline : ℝ
  unit : ℝ
  unit_pos : 0 < unit
  route : nativeOutput X.experiment sample readTime output = offset + gain *
    (∫ z, nativeValue X.experiment X.time X.code component horizon z ∂X.experiment.μ)
  residual : baseline = offset + gain * learnedResidual X.experiment.μ
    (nativePresence X.experiment X.time X.code)
    (nativeValue X.experiment X.time X.code component horizon)
    (nativeRetention X.experiment X.time X.code horizon)
    (nativeOther X.experiment X.time X.code component horizon) baselineDelivery
  scale : unit = gain * (eventDelivery * learningScale X.experiment.μ
    (nativePresence X.experiment X.time X.code)
    (nativeRetention X.experiment X.time X.code horizon))

def CalibratedEpisodes.read {p : ℝ} {X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p} (R : CalibratedEpisodes X) : ℝ :=
  (nativeOutput X.experiment R.sample R.readTime R.output - R.baseline) / R.unit

theorem CalibratedEpisodes.read_eq {p : ℝ} {X : Episodes (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) p} (R : CalibratedEpisodes X)
    (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence) :
    R.read = X.coefficient := by
  exact native_calibrated_mean X.experiment X.time X.code R.component R.horizon X.event
    R.moments (X.law hp hp1 hd).total_pos R.eventDelivery_pos R.sample R.readTime
    R.output R.offset R.gain R.baseline R.unit R.unit_pos R.route R.residual R.scale

end
end MindFormal.EncounterIncidence
