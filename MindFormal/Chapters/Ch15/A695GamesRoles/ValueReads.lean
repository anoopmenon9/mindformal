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

/-- PM3.2 on the finite original ground: full value accounting, every
kind's actual rate and horizon, and the original projected bracket. -/
@[clause "18.13" 2]
theorem result_18_13_2_L697 (a : A) (ell : Fin (N a) × Fin (n a) × V a → ℝ)
    (hl : ∀ c, valueCoefficients ell c ≠ 0 → (E.normal.range a).lower c = none)
    (hu : ∀ c, valueCoefficients ell c ≠ 0 → (E.normal.range a).upper c = none)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ p, ell p * mindValue (E.observed.path a t ω) p.1 p.2.1 p.2.2) -
        (∑ p, ell p * mindValue (E.observed.path a 0 ω) p.1 p.2.1 p.2.2) =
      (∑ c, valueCoefficients ell c *
        (∫ s in Ioc 0 t, writer E a s ω c ∂MathFin.ItoIntegralL2.timeMeasure)) +
        innovation E a (valueCoefficients ell) t ω) ∧
    (∀ t ω, (∑ c, valueCoefficients ell c * writer E a t ω c) =
      ∑ p, ell p * ((E.observed.member a).drift.presence
        (mindTrace (E.observed.path a t ω) p.1) * (E.observed.member a).drift.η p.2.1 *
          (E.observed.member a).drift.response
            (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
              (E.observed.path a t ω) p.2.2) p.2.1)) ∧
    TendstoInMeasure μ
      (BrownianFiltration.quadraticSum (stoppedInnovation E a (valueCoefficients ell) τ) H)
      Filter.atTop (fun ω ↦ (stoppedBracket E a (valueCoefficients ell) H τ ω).toReal) :=
  native_value_read E a ell hl hu H τ hτ

end
end MindFormal.A695GamesRoles
