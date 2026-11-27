import MindTag
import MindFormal.Run.A695GamesRoles.ValueReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- PM3.4 on the supplied complete experiment E, member a, finite horizon
H and stopping time tau: a fixed signed linear value read ell stays exactly
at its entering value iff its complete finite-variation part vanishes at
every stopped time and every ORIGINAL source loading vanishes almost
everywhere before tau. All value kinds, horizons, deliveries, presences and
forecast residuals enter those complete parts. No zero-mean innovation is
inferred from stationarity or a merely local square-integrability bound. -/
@[clause "18.13" 4]
theorem result_18_13_4_L697 (a : A)
    (ell : Fin (N a) × Fin (n a) × V a → ℝ) (H : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ p, ell p * mindValue (E.observed.path a (stopTime (τ ω) t) ω) p.1 p.2.1 p.2.2) =
        ∑ p, ell p * mindValue (E.observed.path a 0 ω) p.1 p.2.1 p.2.2) ↔
    (∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a (valueCoefficients ell) H (stopTime (τ ω) t) ω = 0) ∧
    (∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
      (t : WithTop ℝ≥0) ≤ τ ω → ∀ j, loading E a (valueCoefficients ell) (t, ω) j = 0) :=
  native_value_constancy E a ell H τ hτ

end
end MindFormal.A695GamesRoles
