import MindFormal.Tools.A699Shared.StoppedUnitRow
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.A699Shared.PredictableSections
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- Constant scalar loading on the original source, cut at the actual
stopping time. Its coefficient, quadratic energy and continuous integral
are proved below, rather than postulated as a stopped Brownian law. -/
def stoppedScalarRow (H : ℝ≥0) (χ : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : OriginalRow ℱ μ H Unit :=
  χ • stoppedUnitRow H hτ

theorem stoppedScalarRow_coeff (H : ℝ≥0) (χ : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ z ∂predMeasure ℱ μ H,
      stoppedScalarRow (μ := μ) H χ hτ () z = if z.1 ≤ τ z.2 then χ else 0 := by
  filter_upwards [Lp.coeFn_smul χ (stoppedUnitRow (μ := μ) H hτ ()),
    stoppedUnitRow_coeff (μ := μ) H hτ] with z hsm he
  change (χ • stoppedUnitRow H hτ ()) z = _
  rw [hsm]
  simp only [Pi.smul_apply, smul_eq_mul, he]
  split_ifs <;> simp

theorem stoppedScalarRow_energy_sections (H : ℝ≥0) (χ : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (stoppedScalarRow (μ := μ) H χ hτ) (s, ω) =
        if s ≤ τ ω then χ ^ 2 else 0 := by
  have he := original_row_sections (stoppedScalarRow_coeff (μ := μ) H χ hτ)
  filter_upwards [he] with ω he
  filter_upwards [he] with s hs
  rw [rowEnergyDensity_eq, tsum_fintype, Fintype.sum_unique, hs]
  split_ifs <;> simp

theorem stoppedScalarRow_integral {B : Unit → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (χ : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτH : ∀ ω, τ ω ≤ H) :
    ∀ᵐ ω ∂μ, ∀ s, rowCont hB H (stoppedScalarRow H χ hτ) s ω =
      χ * (B () (min s (τ ω)) ω - B () 0 ω) := by
  filter_upwards [rowCont_smul hB H χ (stoppedUnitRow H hτ),
    stoppedUnitRow_integral hB H hτ hτH] with ω hsm he s
  change rowCont hB H (χ • stoppedUnitRow H hτ) s ω = _
  rw [hsm s, he s]

end
end MindFormal.A699Shared
