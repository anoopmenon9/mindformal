import MindFormal.Run.A683ExperienceMean.Encounter
import MindTag

set_option linter.style.header false

namespace MindFormal.A683ExperienceMean
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Choice
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.26.4; ORDER L684, the complete DW6.3 stationary specialization.
P: E is the supplied complete original-noise experiment: both II writers,
moving gain, every III kind/rate/horizon, full pool/residue, D4, actual IV/V
clocks, pulses, rivals and strict-past returned inputs. Native boundaries
retain only the physical activity floor; W/v are signed and unbounded.
H is the printed positive finite-horizon stationary state/writer/push
integrability hold. Its innovation is the actual original-row increment,
as identified by innovation_original, and its integrability is derived.
hzero assumes only that increment's integral at t is zero. K supplies the
identity response for the tested kind, measurable actual baseline/event
delivery and the displayed joint moments; it supplies no writer balance.
C: the full product balance retains baseline, event-presence and every
other content. The covariance-corrected mean ratio follows only at positive
expected retention. The separate NativeSquare stationary differentiability,
square/product integrability and local domination hold gives E H=E C²/τ.
The product is kept inside its expectation. No whole-process martingale,
UI, loading-square bound, independence, equal rates, invariant existence,
acquisition or desired balance is assumed. No supplied proof steps. -/
@[clause "16.26" 4]
theorem result_16_26_4_L684
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hzero : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0)
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁) :
    ((∫ ω, retention E a i v 0 ω * mindValue (E.observed.path a 0 ω) i k v ∂μ) =
      d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
      d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
      (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ)) ∧
    (0 < (∫ ω, retention E a i v 0 ω ∂μ) →
      (∫ ω, mindValue (E.observed.path a 0 ω) i k v ∂μ) =
        (d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
         d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
         (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ) -
         EncounterIncidence.jointCovariance μ (retention E a i v 0)
           (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v)) /
          (∫ ω, retention E a i v 0 ω ∂μ)) ∧
    (∀ _S : NativeSquare E a i,
      (∫ ω, retention E a i v 0 ω ∂μ) =
        (∫ ω, (presence E a i 0 ω) ^ 2 ∂μ) / (E.observed.member a).drift.τ v) :=
  ⟨stationary_product E boundary a t i k v H hzero event d₀ d₁ K,
    fun hH ↦ stationary_covariance E boundary a t i k v H hzero event d₀ d₁ K hH,
    native_retention E a i v⟩

end
end MindFormal.A683ExperienceMean
