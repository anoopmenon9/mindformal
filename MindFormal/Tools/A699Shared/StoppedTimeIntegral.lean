import MindFormal.Tools.GroupsWorld.TimeVariation
import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.A699Shared.PredictableSections
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

theorem timePrimitive_stopped (H τ : ℝ≥0) (hτ : τ ≤ H) (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
    timePrimitive H (fun s ↦ if s ≤ τ then v s else 0) t =
      ∫ s in Ioc 0 (min t τ), v s ∂timeMeasure := by
  change (∫ s in Ioc 0 (min t H), (Iic τ).indicator v s ∂timeMeasure) = _
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic]
  simp only [min_assoc, min_eq_right hτ]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {ℱ : Filtration ℝ≥0 mΩ}

theorem restricted_original_coeff {H : ℝ≥0} (r : OriginalRow ℱ μ H J)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (j : J) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      restrictRow H (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hτ) r j (t, ω) = if t ≤ τ ω then r j (t, ω) else 0 := by
  have he := original_row_sections (coeFn_indicatorCLM _ (measurableSet_stopSet hτ) (r j))
  filter_upwards [he] with ω hω
  filter_upwards [hω] with t ht
  simpa only [restrictRow, stopSet, indicator_apply, mem_ofPred_eq, WithTop.coe_le_coe] using ht

end
end MindFormal.A699Shared
