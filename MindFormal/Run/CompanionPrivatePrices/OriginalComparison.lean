import MindFormal.Run.CompanionPrivatePrices.InnovationBudget

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Market A595Trade
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Primitive finite comparison obligations. `margins` is the complete
guard/score/release/priority certificate on the raw-input/initial enclosure
and bounded ORIGINAL innovations, including all other writers. No desired
price, event, decoder, positive native acceptance or conditional TV is data.
The reference acceptance reserve is the printed strict denominator margin. -/
structure OriginalMargins where
  experiment : Θ → CompleteExperiment (A := Fin N) (N := M) (n := n)
    (V := V) (Λ := Λ) hB
  floor : ∀ θ, A674GeneralNoise.FloorOnly (experiment θ)
  protocol : Θ → PriceProtocol M K
  price : Fin K → ℝ
  distinct : Function.Injective price
  priced : ∀ θ, (protocol θ).Priced price
  packets : (θ : Θ) → ℝ≥0 → (protocol θ).Snapshot → Ω → GroupInput (Fin N) M
  world : ∀ θ t h ω, (experiment θ).receipts.emit t h ω =
    packets θ t ((protocol θ).snapshot h) ω
  horizon : ℝ≥0
  window : ℕ
  window_positive : 0 < window
  reference : Θ → Ω → Histories M
  measurable : ∀ θ, Measurable (reference θ)
  enclosure : Θ → Set Ω
  enclosure_measurable : ∀ θ, MeasurableSet (enclosure θ)
  otherFailure : Θ → ℝ
  other : ∀ θ, 1 - otherFailure θ ≤ μ.real (enclosure θ)
  covered : ∀ θ ω, ω ∈ enclosure θ →
    horizon ≤ ((experiment θ).equations.window window).time ω
  scale : Θ → NativeCoordinate M n V Λ → ℝ
  bound : Θ → NativeCoordinate M n V Λ → ℝ
  nonnegative : ∀ θ q, 0 ≤ scale θ q ∧ 0 ≤ bound θ q
  strict : ∀ θ q, 0 < scale θ q → 0 < bound θ q
  energy : ∀ θ q, ∀ᵐ ω ∂μ, ω ∈ enclosure θ →
    ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 (window : ℝ≥0)),
      ∑ j, (((experiment θ).equations.window window).rows q.1 q.2 j (t, ω)) ^ 2 ≤
        (scale θ q) ^ 2
  margins : ∀ θ ω, ω ∈ enclosure θ →
    (∀ (a : Fin N) (t : ℝ≥0), t ≤ horizon → ∀ i,
      |rowCont hB window (((experiment θ).equations.window window).rows a i) t ω| ≤
        bound θ ⟨a, i⟩) →
    (protocol θ).Certificate (experiment θ).observed horizon ω (reference θ ω)
  reserve : ∀ θ,
    min 1 (otherFailure θ + ∑ q, excursionBill window (scale θ q) (bound θ q)) <
      ∑ k, (MarkedMass.ofLaw μ (fun ω ↦ (protocol θ).read (reference θ ω))
        ((protocol θ).read_measurable (measurable θ))).mass (some k)

namespace OriginalMargins
variable (A : OriginalMargins (Θ := Θ) (K := K) (M := M) (n := n)
  (V := V) (Λ := Λ) (hB := hB))

def failure (θ : Θ) : ℝ :=
  min 1 (A.otherFailure θ + ∑ q, excursionBill A.window (A.scale θ q) (A.bound θ q))

/-- The common good event is constructed, rather than supplied at the
chance to be proved. Correlated prices share one all-coordinate union bill. -/
theorem event (θ : Θ) : ∃ good : Set Ω, MeasurableSet good ∧
    good ⊆ A.enclosure θ ∧ μ.real goodᶜ ≤ A.failure θ ∧
    ∀ ω ∈ good, (A.protocol θ).Certificate (A.experiment θ).observed A.horizon ω
      (A.reference θ ω) := by
  obtain ⟨good, hm, subset, bad, full⟩ := native_innovation_event (A.experiment θ)
    A.window A.window_positive A.horizon (A.enclosure θ) (A.enclosure_measurable θ)
    (A.otherFailure θ) (A.other θ) (A.covered θ) (A.scale θ) (A.bound θ)
    (A.nonnegative θ) (A.strict θ) (A.energy θ)
  exact ⟨good, hm, subset, bad, fun ω hω ↦ A.margins θ ω (subset hω)
    (fun a t ht i ↦ (full ω hω a t ht).2 i)⟩

/-- First native consumer of the original-row budget: a complete finite
comparison with the original world and reference, and a proved bad-event bill. -/
def comparison : NativeComparison (Θ := Θ) (K := K) (M := M) (n := n)
    (V := V) (Λ := Λ) (hB := hB) where
  experiment := A.experiment
  floor := A.floor
  protocol := A.protocol
  price := A.price
  distinct := A.distinct
  priced := A.priced
  packets := A.packets
  world := A.world
  horizon := A.horizon
  reference := A.reference
  measurable := A.measurable
  good := fun θ ↦ (A.event θ).choose
  epsilon := A.failure
  decisions := fun θ ↦ (A.event θ).choose_spec.2.2.2
  bad := fun θ ↦ (A.event θ).choose_spec.2.2.1
  reserve := A.reserve

theorem accepted (θ : Θ) :
    0 < ∑ k, A.comparison.channel.mass θ k ∧
    tv (A.comparison.channel.law θ) (A.comparison.referenceLaw θ) ≤
      min 1 (2 * A.failure θ /
        ((∑ k, A.comparison.referenceMass θ k) - A.failure θ)) :=
  A.comparison.native_transfer θ

end OriginalMargins
end
end MindFormal.CompanionPrivatePrices
