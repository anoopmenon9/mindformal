import MindFormal.Tools.A699Shared.CalibratedChartIto
import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- Primitive data of an actual calibrated scalar window stopped at its
first awareness hit or horizon, within the original finite-source native
run. Every field is a physical equation, coefficient, measurability or
floor condition; there is no transformed equation, proximity, passage law
or success premise. The complete target U can depend on all native writers
and on the full original history. Run adapters extract this data from the
supplied native experiment; the reference is constructed independently. -/
structure CalibratedWindow {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (ν χ α : ℝ) where
  X : ℝ≥0 → Ω → ℝ
  U : ℝ≥0 → Ω → ℝ
  K : ℝ≥0 → Ω → ℝ
  A : ℝ≥0 → Ω → ℝ
  c : Ω → ℝ
  j₀ : J
  r : OriginalRow ℱ μ H J
  τ : Ω → ℝ≥0
  stop_eq : ∀ ω, τ ω = cappedLevelHit X α H ω
  stopping : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  adapted : StronglyAdapted ℱ X
  c_measurable : Measurable c
  A_measurable : ∀ t, Measurable (A t)
  equation : ∀ᵐ ω ∂μ, ∀ t, X t ω = c ω + A t ω + rowCont hB H r t ω
  drift_integrable : ∀ᵐ ω ∂μ, IntegrableOn
    (fun t ↦ if t ≤ τ ω then ν * (U t ω - X t ω) else 0) (Ioc 0 H) timeMeasure
  finite_part : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 H, A t ω =
    timePrimitive H (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0) t + K t ω
  K_continuous : ∀ᵐ ω ∂μ, Continuous fun t ↦ K t ω
  K_monotone : ∀ᵐ ω ∂μ, MonotoneOn (fun t ↦ K t ω) (Icc 0 H)
  K_floor : ∀ᵐ ω ∂μ, ∀ a d : ℝ≥0, a ≤ d → d ≤ H →
    (∀ t ∈ Icc a d, 0 < X t ω) → K a ω = K d ω
  range : ∀ᵐ ω ∂μ, ∀ t ≤ H, X t ω ∈ Icc 0 α
  target_nonnegative : ∀ᵐ ω ∂μ, ∀ t ≤ H, 0 ≤ U t ω
  coefficients : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), r j (t, ω) =
    if t ≤ τ ω then if j = j₀ then
      calibratedAmplitude ν χ α (U t ω) (X t ω) else 0 else 0

namespace CalibratedWindow
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {H : ℝ≥0} {ν χ α : ℝ}

theorem stop_le (D : CalibratedWindow hB H ν χ α) (ω : Ω) : D.τ ω ≤ H := by
  rw [D.stop_eq]
  exact cappedLevelHit_le _ _ _ _

theorem predictable (D : CalibratedWindow hB H ν χ α) : IsStronglyPredictable ℱ D.X :=
  D.adapted.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (D.continuous ω).continuousWithinAt)

end CalibratedWindow
end
end MindFormal.A699Shared
