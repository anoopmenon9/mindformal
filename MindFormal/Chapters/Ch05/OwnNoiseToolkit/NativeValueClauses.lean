import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueComparison
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueHistory
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueStationary
set_option linter.style.header false

/-! Entire conditional F1.3--8 scope of 05.28.5. The sharper response
subclass, finite original-noise bills and held comparisons remain distinct.
Neither stationary existence nor a laboratory confidence report is asserted. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set OwnNoiseToolkit ItoFiltration
open scoped NNReal ENNReal BigOperators

/-- Exact native statement packaged as a universally quantified clause component. -/
def AcquisitionLower (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t pLo pHi χ KLo b : ℝ} (_h₀ : 0 ≤ t₀) (_ht : 0 ≤ t)
    (_hpLo : 0 < pLo) (_hKLo : 0 < KLo)
    (_hstart : ownValue E ω i m a t₀ = 0)
    (_hp : ∀ s ∈ Icc 0 t, pLo ≤ (E.supportHistory ω).p (t₀ + s) i ∧
      (E.supportHistory ω).p (t₀ + s) i ≤ pHi)
    (_hrate : ∀ s ∈ Icc 0 t, |presenceRate (E.supportHistory ω) i (t₀ + s)| ≤ χ)
    (_hdelivery : ∀ s ∈ Icc 0 t,
      KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s))
    (_hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b),
    acquiredLower (E.mind.η m * pLo * KLo)
      (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b ≤ ownValue E ω i m a (t₀ + t)

/-- Exact native statement packaged as a universally quantified clause component. -/
def AcquisitionBounds (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t pLo pHi χ KLo KHi b : ℝ} (_h₀ : 0 ≤ t₀) (_ht : 0 ≤ t)
    (_hpLo : 0 < pLo) (_hKLo : 0 < KLo)
    (_hstart : ownValue E ω i m a t₀ = 0)
    (_hp : ∀ s ∈ Icc 0 t, pLo ≤ (E.supportHistory ω).p (t₀ + s) i ∧
      (E.supportHistory ω).p (t₀ + s) i ≤ pHi)
    (_hrate : ∀ s ∈ Icc 0 t, |presenceRate (E.supportHistory ω) i (t₀ + s)| ≤ χ)
    (_hdelivery : ∀ s ∈ Icc 0 t,
      KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s) ∧
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s) ≤ KHi)
    (_hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b),
    acquiredLower (E.mind.η m * pLo * KLo)
        (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b ≤
      ownValue E ω i m a (t₀ + t) ∧
    ownValue E ω i m a (t₀ + t) ≤
      acquiredUpper (E.mind.η m * pHi * KHi)
        (acquisitionCap (E.mind.η m) (E.mind.τ a) pHi χ) t b

/-- Exact native statement packaged as a universally quantified clause component. -/
def RetentionLower (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t p Q L Jv b V : ℝ} (_h₀ : 0 ≤ t₀) (_ht : 0 ≤ t) (_hV : 0 < V)
    (_hstart : V ≤ ownValue E ω i m a t₀)
    (_hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p (t₀ + s) i ≤ p)
    (_hQ : (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p (t₀ + s) i ^ 2) ≤ Q)
    (_hL : E.mind.η m * (∫ s in (0 : ℝ)..t, (E.supportHistory ω).p (t₀ + s) i *
      |(E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m +
        otherForecast (E.supportHistory ω) i m a (t₀ + s)|) ≤ L)
    (_hJ : (∫ s in (0 : ℝ)..t, |phaseLoss (E.supportHistory ω) i m a t₀ s|) ≤ Jv)
    (_hnoise : ∀ s ∈ Icc 0 t, |phaseNoise (E.supportHistory ω) i m a t₀ s| ≤ b),
    retainedLower V (retentionCap (E.mind.η m) (E.mind.τ a) Q p) L Jv b ≤
      ownValue E ω i m a (t₀ + t)

/-- Exact native statement packaged as a universally quantified clause component. -/
def HeldComparison (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t p K : ℝ} (_h₀ : 0 ≤ t₀) (_ht : 0 ≤ t) (_hp0 : 0 < p)
    (_hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p (t₀ + s) i = p)
    (_hdelivery : ∀ s ∈ Icc 0 t,
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input (t₀ + s)) m = K)
    (_hother : ∀ s ∈ Icc 0 t, otherForecast (E.supportHistory ω) i m a (t₀ + s) = 0)
    (_hnoise : ∀ s ∈ Icc 0 t, phaseNoise (E.supportHistory ω) i m a t₀ s = 0),
    ownValue E ω i m a (t₀ + t) = heldValue (ownValue E ω i m a t₀)
      (E.mind.η m) (E.mind.τ a) p K t

/-- Exact native statement packaged as a universally quantified clause component. -/
def StationaryBalance (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) (t : ℝ≥0) (_ht : 0 < t)
    (_hL2 : ∀ k, MemLp (Retelling.nativeLoading E (.inr (.inr (.inl (i, m, a)))) k) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (_hstate0 : Integrable (fun ω ↦ ownValue E ω i m a 0) E.ground.μ)
    (_hstatet : Integrable (fun ω ↦ ownValue E ω i m a t) E.ground.μ)
    (_hstate : (∫ ω, ownValue E ω i m a t ∂E.ground.μ) =
      ∫ ω, ownValue E ω i m a 0 ∂E.ground.μ)
    (_hdrift : Integrable (fun z : ℝ × Ω ↦
      assembledDrift (E.supportHistory z.2).data ((E.supportHistory z.2).input z.1)
        ((E.supportHistory z.2).pulse z.1) ((E.supportHistory z.2).state z.1) (.inr (.inr
          (.inl (i, m, a)))))
      ((volume.restrict (uIoc 0 (t : ℝ))).prod E.ground.μ))
    (_hstationary : ∀ s ∈ Icc 0 (t : ℝ),
      (∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inr (.inl (i,
          m, a)))) ∂E.ground.μ) =
      ∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inr (.inr (.inl (i,
          m, a)))) ∂E.ground.μ),
    (∫ ω, (E.supportHistory ω).p 0 i * E.mind.η m * responseAt (E.supportHistory ω) a 0 m
      ∂E.ground.μ) = 0

/-- Exact native statement packaged as a universally quantified clause component. -/
def AcquiredRetained (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    (A : TrainingHistory E ω i m a)
    (R : RetentionHistory E ω i m a (A.start + A.duration)) (_hpositive : 0 < A.lower),
    A.lower ≤ ownValue E ω i m a (A.start + A.duration) ∧
      ownValue E ω i m a (A.start + A.duration) ≤ A.upper ∧
      retainedLower A.lower
        (retentionCap (E.mind.η m) (E.mind.τ a) R.dose R.presenceCap)
        R.delivery R.variation R.noise ≤
          ownValue E ω i m a (A.start + A.duration + R.duration)

/-- Exact native statement packaged as a universally quantified clause component. -/
def LearnedDifference (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (ω₁ ω₂ : Ω)
    (_hresponse : ∀ z, E.mind.response z = z) (i₁ i₂ : Fin N) (m : Fin n) (a : T)
    (A₁ : TrainingHistory E ω₁ i₁ m a) (A₂ : TrainingHistory E ω₂ i₂ m a),
    A₁.lower - A₂.upper ≤
      ownValue E ω₁ i₁ m a (A₁.start + A₁.duration) -
        ownValue E ω₂ i₂ m a (A₂.start + A₂.duration)

/-- The complete source calculation: original adapted-integral exposure law,
exact lower acquisition without an upper-forcing premise, the optional upper
bound, finite retention and its acquired-history caller, held solution and
necessary stationary balance. The full Claim/Boundary remains conditional. -/
structure MarginIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  exposure : ExposureIdentity Ω N n T Λ J
  own_acquisition_lower : AcquisitionLower Ω N n T Λ J
  own_acquisition_bounds : AcquisitionBounds Ω N n T Λ J
  own_retention_lower : RetentionLower Ω N n T Λ J
  own_held_value : HeldComparison Ω N n T Λ J
  stationary_value_balance : StationaryBalance Ω N n T Λ J
  own_acquired_retained : AcquiredRetained Ω N n T Λ J
  own_learned_difference : LearnedDifference Ω N n T Λ J
  higher_delivery : ∀ (initial η τ p K₁ K₂ t : ℝ),
    0 < η → 0 < τ → 0 < p → 0 < t → K₁ < K₂ →
      heldValue initial η τ p K₁ t < heldValue initial η τ p K₂ t
  held_deviation : ∀ (initial η τ p K t : ℝ),
    |heldValue initial η τ p K t - τ * K / p| =
      |initial - τ * K / p| * Real.exp (-η * p^2 * t / τ)
  held_limit : ∀ (initial η τ p K : ℝ), 0 < η → 0 < τ → 0 < p →
    Tendsto (heldValue initial η τ p K) atTop (𝓝 (τ * K / p))

theorem marginIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : MarginIdentity Ω N n T Λ J where
  exposure := exposureIdentity Ω N n T Λ J
  own_acquisition_lower := own_acquisition_lower
  own_acquisition_bounds := own_acquisition_bounds
  own_retention_lower := own_retention_lower
  own_held_value := own_held_value
  stationary_value_balance := stationary_value_balance
  own_acquired_retained := own_acquired_retained
  own_learned_difference := own_learned_difference
  higher_delivery := fun _ _ _ _ _ _ _ ↦ heldValue_delivery_strict
  held_deviation := heldValue_deviation
  held_limit := fun _ _ _ _ _ ↦ heldValue_limit

end
end MindFormal.ValueRetention
