import MindFormal.Run.A617Choice.Encounter
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.26.4; ORDER L621, full centered DW6.3 on an existing native regime.
P: E retains the complete pool, both writers, all kinds/horizons, D4,
original noises, native clocks/pulses and actual returned inputs, with
physical zero-floor activity and signed unbounded W/v. H is the printed
stationary integrable state/writer/regulator hold for this actual III row.
K states identity k for this kind, actual baseline plus event delivery,
measurability and all displayed joint moments; it contains no balance.
hm is the actual original innovation's true-martingale hold. Its initial
value and mean are proved zero on the original rows, not inferred from
stationarity, localization or L1. C: the complete product balance holds;
the mean-value ratio follows only if E H is positive, retaining the
other-content term and Cov(H,v). At the additional printed stationary
square differentiability/integrability hold, expressed by NativeSquare's
actual curve, path derivatives and integrable local bound, E H=E C^2/tau.
No invariant law, convergence, independence, equality of rates or desired
writer equality is supplied. No supplied steps. -/
@[clause "16.26" 4]
theorem result_16_26_4_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hm : OriginalMartingale E a (.inr (.inr (.inl (i, k, v)))))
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
  ⟨stationary_product E boundary a t i k v H hm event d₀ d₁ K,
    fun hH ↦ stationary_covariance E boundary a t i k v H hm event d₀ d₁ K hH,
    native_retention E a i v⟩

end
end MindFormal.A617Choice
