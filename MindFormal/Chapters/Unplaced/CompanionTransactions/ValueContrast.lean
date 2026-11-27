import MindFormal.Run.CompanionTransactions.ValueContrast
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open CountableScopeRepair.CompleteProjection
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- 18.3.1. At a fixed shared value element/horizon, annihilating the
actual presence direction at every relevant time cancels the integrated
systematic change. The full III/D4 writer and native zero activity floor
are used; original innovations are retained and need not be zero. -/
@[clause "18.3" 1]
theorem result_18_3_1 (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : Fin (N a) → ℝ) (b : Fin (n a)) (h : V a) (H : ℝ≥0)
    (balance : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * (E.observed.member a).presence
        (mindTrace (E.observed.path a t ω) i)) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a (valueBand ell b h) H t ω = 0 :=
  native_value_finite_zero E floor a ell b h H balance

/-- 18.3.2. Also annihilating the original loading rows gives pathwise
constancy of the value contrast simultaneously throughout the horizon.
The innovation cancellation is proved by the original-noise stochastic
integral theorem; it is not supplied as a desired zero innovation. -/
@[clause "18.3" 2]
theorem result_18_3_2 (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : Fin (N a) → ℝ) (b : Fin (n a)) (h : V a) (H : ℝ≥0)
    (balance : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * (E.observed.member a).presence
        (mindTrace (E.observed.path a t ω) i)) = 0)
    (rows : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ j,
      (∑ i, ell i * (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
          (.inr (.inr (.inl (i, b, h)))) j) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * mindValue (E.observed.path a t ω) i b h) =
        ∑ i, ell i * mindValue (E.observed.path a 0 ω) i b h :=
  native_value_constant E floor a ell b h H balance rows

end
end MindFormal.CompanionTransactions
