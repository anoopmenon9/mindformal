import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.A699Shared.PredictableSections
import MindFormal.Tools.GroupsWorld.RowCutMaximal
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- One specified original source, stopped at the actual stopping time.
All other original sources stay in the same ground with zero coefficient
in this row; no independence from the native state is introduced. -/
def stoppedCoordinateRow (H : ℝ≥0) (j₀ : J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : OriginalRow ℱ μ H J :=
  restrictRow H (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
    (constantOriginalRow H (fun j ↦ if j = j₀ then 1 else 0))

theorem stoppedCoordinateRow_coeff (H : ℝ≥0) (j₀ : J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (j : J) :
    ∀ᵐ z ∂predMeasure ℱ μ H, stoppedCoordinateRow (μ := μ) H j₀ hτ j z =
      if z.1 ≤ τ z.2 then if j = j₀ then 1 else 0 else 0 := by
  filter_upwards [coeFn_indicatorCLM _ (measurableSet_stopSet hτ)
    (constRow (ℱ := ℱ) (μ := μ) H (if j = j₀ then 1 else 0)),
      coeFn_constRow (ℱ := ℱ) (μ := μ) H (if j = j₀ then 1 else 0)] with z hi hc
  change stoppedCoordinateRow H j₀ hτ j z = _
  change stoppedCoordinateRow H j₀ hτ j z = _ at hi
  rw [hi]
  simp only [indicator_apply, stopSet, Set.mem_ofPred_eq, WithTop.coe_le_coe, hc]

theorem stoppedCoordinateRow_integral {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j₀ : J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτH : ∀ ω, τ ω ≤ H) :
    ∀ᵐ ω ∂μ, ∀ s, rowCont hB H (stoppedCoordinateRow H j₀ hτ) s ω =
      B j₀ (min s (τ ω)) ω - B j₀ 0 ω := by
  have h := stopped_constant_row hB H (fun j ↦ if j = j₀ then 1 else 0)
    (stoppedCoordinateRow H j₀ hτ) hτ
    (fun j ↦ stoppedCoordinateRow_coeff H j₀ hτ j)
  filter_upwards [h] with ω hω s
  simpa [min_eq_left ((min_le_right s (τ ω)).trans (hτH ω))] using hω s

omit [Fintype J] [DecidableEq J] [IsProbabilityMeasure μ] in
theorem original_row_sub_coeff {H : ℝ≥0} (r q : OriginalRow ℱ μ H J) (j : J) :
    ∀ᵐ z ∂predMeasure ℱ μ H, (r - q) j z = r j z - q j z := by
  exact Lp.coeFn_sub (r j) (q j)

end
end MindFormal.A699Shared
